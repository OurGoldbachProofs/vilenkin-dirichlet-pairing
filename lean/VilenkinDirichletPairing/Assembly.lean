import VilenkinDirichletPairing.Interfaces

/-!
# Vilenkin–Dirichlet Cross-Basis & Digit-by-Digit Pairing: Assembled Theorems

This module exports user-facing theorems built cleanly on top of the typed `Prop`
interfaces in `Interfaces.lean` (zero `sorry`, zero custom axioms).

Key exports:
1. `cross_basis_support_uncertainty`: unconditional pure-Mathlib proof of the
   cross-basis support uncertainty bound `1 ≤ μ^2 * s_V * s_D`.
2. `vilenkin_dirichlet_block_dichotomy`: for `b ≥ 3`, exact iff characterization of
   non-vanishing entries in the full-conductor Vilenkin–Dirichlet cross-basis matrix.
3. `digit_pairing_uniform_contraction`: glues Task 7 (Frobenius `2×2` minor contraction)
   and Task 8 (Master Digit-by-Digit Pairing Inequality Eq. 8) into a single
   ready-to-use exponential contraction bound `(√(1 - Δ0)) ^ m`.
4. Convenience wrappers (`midpoint_character_linearization`, `two_step_coherence_envelope`,
   `odd_top_row_cotangent_identity`, `sparse_alphabet_shifted_char_power_saving`,
   `fixed_digit_sum_shifted_char_power_saving`) for downstream Lean 4 projects.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VilenkinDirichletPairing

/-- Pure-Mathlib cross-basis support uncertainty principle:
if `E = ‖f‖₂² > 0`, `m_inf² ≤ μ² * s_V * E` (pointwise Cauchy–Schwarz against the
cross-basis coherence `μ`), and `E ≤ s_D * m_inf²` (Parseval on the Dirichlet support),
then `1 ≤ μ² * s_V * s_D`. -/
theorem cross_basis_support_uncertainty
    (s_V s_D μ m_inf E : ℝ)
    (hE : 0 < E) (hsD : 0 ≤ s_D)
    (h1 : m_inf ^ 2 ≤ μ ^ 2 * s_V * E)
    (h2 : E ≤ s_D * m_inf ^ 2) :
    1 ≤ μ ^ 2 * s_V * s_D := by
  have hmul : E ≤ s_D * (μ ^ 2 * s_V * E) := by
    calc
      E ≤ s_D * m_inf ^ 2 := h2
      _ ≤ s_D * (μ ^ 2 * s_V * E) := mul_le_mul_of_nonneg_left h1 hsD
  nlinarith

/-- Full-conductor exact non-vanishing dichotomy for all bases `b ≥ 3` and heights `h ≥ 2`:
given a primitive character `χ mod b^h` with top-layer parameter `c`, a unit lowest digit
`a < b`, and a unit top frequency `r_{h-1}`, the fixed-lowest-digit Vilenkin–Dirichlet
inner product is nonzero if and only if `a * r_{h-1} ≡ c (mod b)`. -/
theorem vilenkin_dirichlet_block_dichotomy
    (hBlock : BlockSelectionInput) (hNonvanish : FullConductorNonvanishingInput)
    (b h : ℕ) (hb : 3 ≤ b) (hh : 2 ≤ h)
    (χ : DirichletCharacter ℂ (b ^ h)) (c : ℤ)
    (hprim : DirichletCharacter.IsPrimitive χ)
    (hχc : ∀ z : ℤ,
      χ ((1 + ((b ^ (h - 1) : ℕ) : ℤ) * z : ℤ) : ZMod (b ^ h)) =
        eAdd (((c * z : ℤ) : ℂ) / (b : ℂ)))
    (r : Fin h → ℕ) (a : ℕ) (ha : a < b)
    (ha_cop : Nat.Coprime a b)
    (hr_cop : Nat.Coprime (r ⟨h - 1, by omega⟩) b) :
    fixedLowDigitInner b h r a χ ≠ 0 ↔
      ((b : ℤ) ∣ (a : ℤ) * (r ⟨h - 1, by omega⟩ : ℤ) - c) := by
  constructor
  · intro hne
    by_contra hndvd
    exact hne (hBlock.vanish b h (by omega) hh χ c hχc r a ha ha_cop hndvd)
  · intro hdvd
    exact hNonvanish.nonvanish b h hb hh χ c hprim hχc r a ha ha_cop hr_cop hdvd

/-- Glued exponential digit-by-digit pairing bound:
if every layer `i : Fin m` of independent digit distributions `(P i, Q i)` admits a
`2 × 2` pair `(d1 i, d2 i, z1 i, z2 i)` whose Frobenius minor margin satisfies
`Δ0 ≤ pairingStepDelta b (P i) (Q i) v (d1 i) (d2 i) (z1 i) (z2 i)` (with `0 ≤ Δ0 ≤ 1`),
then for arbitrary 1-bounded lower-digit entangled phases `φ` and boundary weights `fIn, fOut`,
the bilinear expectation decays exponentially as `(√(1 - Δ0)) ^ m`. -/
theorem digit_pairing_uniform_contraction
    (hStep : PairingStepContractionInput) (hMaster : DigitPairingMasterInput)
    (b m : ℕ) (hb : 2 ≤ b)
    (P Q : Fin m → Fin b → ℝ) (v : ℤ) (Δ0 : ℝ)
    (hΔ0_le : Δ0 ≤ 1)
    (hP_nn : ∀ i d, 0 ≤ P i d) (hQ_nn : ∀ i z, 0 ≤ Q i z)
    (hP_sum : ∀ i, (∑ d : Fin b, P i d) = 1) (hQ_sum : ∀ i, (∑ z : Fin b, Q i z) = 1)
    (hMargin : ∀ i : Fin m, ∃ d1 d2 z1 z2 : Fin b,
      Δ0 ≤ pairingStepDelta b (P i) (Q i) v d1 d2 z1 z2)
    (φ : ∀ i : Fin m, (Fin i.1 → Fin b) → Fin b → ℂ)
    (fIn fOut : (Fin m → Fin b) → ℂ)
    (hφ : ∀ i pre z, ‖φ i pre z‖ ≤ 1)
    (hfIn : ∀ a, ‖fIn a‖ ≤ 1) (hfOut : ∀ y, ‖fOut y‖ ≤ 1) :
    ‖∑ a : Fin m → Fin b, ∑ y : Fin m → Fin b,
      (((∏ i : Fin m, P i (a i) * Q i (y i)) : ℝ) : ℂ) *
        fIn a * fOut y *
        ∏ i : Fin m,
          (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
            eAdd ((((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ)) / (b : ℂ)))‖ ≤
      (Real.sqrt (1 - Δ0)) ^ m := by
  have h1mΔ : 0 ≤ 1 - Δ0 := by linarith
  have hρ_nn : ∀ _i : Fin m, 0 ≤ Real.sqrt (1 - Δ0) := fun _ => Real.sqrt_nonneg _
  have hOp : ∀ (i : Fin m) (x : Fin b → ℂ),
      (∑ z : Fin b, ‖∑ d : Fin b, pairingMatrix b (P i) (Q i) v z d * x d‖ ^ 2) ≤
        (Real.sqrt (1 - Δ0)) ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2 := by
    intro i x
    rcases hMargin i with ⟨d1, d2, z1, z2, hΔi⟩
    have hstep := (hStep.contract b hb (P i) (Q i) v (hP_nn i) (hQ_nn i) (hP_sum i) (hQ_sum i)).2
      d1 d2 z1 z2 x
    have hcoef : 1 - pairingStepDelta b (P i) (Q i) v d1 d2 z1 z2 ≤ (Real.sqrt (1 - Δ0)) ^ 2 := by
      rw [Real.sq_sqrt h1mΔ]
      linarith
    have hx_nn : 0 ≤ ∑ d : Fin b, ‖x d‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact le_trans hstep (mul_le_mul_of_nonneg_right hcoef hx_nn)
  have hbound :=
    hMaster.master b m hb P Q (fun _ => Real.sqrt (1 - Δ0)) v
      hP_nn hQ_nn hP_sum hQ_sum hρ_nn hOp φ fIn fOut hφ hfIn hfOut
  simpa [Finset.prod_const, Finset.card_fin] using hbound

/-- Convenience wrapper for Task 1: midpoint `b`-adic linearization of `χ mod b^k`. -/
theorem midpoint_character_linearization
    (hAll : VdpAllInputs)
    (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)) :
    let n := k / 2
    let t := k - n
    ∃ c : ℤ,
      (DirichletCharacter.IsPrimitive χ → Nat.Coprime c.natAbs b) ∧
      ∀ (a u y : ℤ),
        (a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1 →
        χ ((a + ((b ^ t : ℕ) : ℤ) * y : ℤ) : ZMod (b ^ k)) =
          χ (a : ZMod (b ^ k)) *
            eAdd ((((c * u * y : ℤ) : ℂ)) / ((b ^ n : ℕ) : ℂ)) :=
  hAll.midpoint.linearize b k hb hk χ

/-- Convenience wrapper for Task 4: arbitrary-base two-step transfer operator bound and
`D_b(1/2) ≤ (2/π)(2 + log b)`. -/
theorem two_step_coherence_envelope
    (hAll : VdpAllInputs) (b : ℕ) (hb : 2 ≤ b) :
    (∀ x : ℝ, oneStepTransfer b x ≤ oneStepTransfer b (1 / 2)) ∧
    oneStepTransfer b (1 / 2) ≤ (2 / Real.pi) * (2 + Real.log (b : ℝ)) ∧
    ∀ (C : ℝ), (∀ a < b, ∀ x : ℝ, twoStepTransfer b a x ≤ C) →
      ∀ (n : ℕ) (w : Fin n → ℕ),
        (∑ j ∈ Finset.range (b ^ n),
          ∏ i : Fin n,
            transferWeight b ((((b ^ i.1 * j : ℕ) : ℝ) / ((b ^ n : ℕ) : ℝ)) - ((w i : ℝ) / (b : ℝ)))) ≤
          C ^ (n / 2) * (oneStepTransfer b (1 / 2)) ^ (n % 2) :=
  hAll.transferOp.bound b hb

/-- Convenience wrapper for Task 9: shifted primitive character power saving on any
sparse or missing-digit alphabet `A ⊆ Fin b` (`b ≥ 3`) containing two digits with
coprime difference. -/
theorem sparse_alphabet_shifted_char_power_saving
    (hAll : VdpAllInputs)
    (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b)
    (hd1 : d1 ∈ A) (hd2 : d2 ∈ A)
    (hcop : Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin b),
        Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
        ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
          ‖∑ x ∈ digitAlphabetSet b k (by omega) a0 A,
              starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
            C * ((b ^ k : ℕ) : ℝ) ^ (-η) * ((digitAlphabetSet b k (by omega) a0 A).card : ℝ) :=
  hAll.missingDigit.power_saving b hb A d1 d2 hd1 hd2 hcop

/-- Convenience wrapper for Task 10: shifted primitive character power saving on every
interior fixed digit-sum layer `εk ≤ ∑ x_j ≤ (b - 1 - ε)k` for all bases `b ≥ 2`. -/
theorem fixed_digit_sum_shifted_char_power_saving
    (hAll : VdpAllInputs)
    (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < ((b - 1 : ℕ) : ℝ) / 2) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k m : ℕ) (hk : 4 ≤ k),
        ε * (k : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (((b - 1 : ℕ) : ℝ) - ε) * (k : ℝ) →
        ∀ (h0 : ℤ) (a0 : Fin b),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
          ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
            ‖∑ x ∈ fixedDigitSumSet b k m a0,
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
              C * ((b ^ k : ℕ) : ℝ) ^ (-η) * ((fixedDigitSumSet b k m a0).card : ℝ) :=
  hAll.fixedDigitSum.power_saving b hb ε hε_pos hε_lt

end VilenkinDirichletPairing
