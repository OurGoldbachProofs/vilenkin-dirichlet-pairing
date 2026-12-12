import VilenkinDirichletPairing.Defs

/-!
# Community Task Split Interfaces (`L-goldbach-vdp-*`)

Every leaf theorem published to `https://www.goldbach.tech` (`route_id = vilenkin-dirichlet-pairing`)
is represented here as a typed `Prop` structure (NEVER as a custom `axiom`).

Once community proofs land in `goldbach-proofs`, each `Prop` structure is instantiated with a
1-line adapter in `Harvest.lean`, turning all assembled theorems in `Assembly.lean` and
`Examples.lean` into zero-input pure-Mathlib theorems depending strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VilenkinDirichletPairing

/-- Task 1 (`L-goldbach-vdp-midpoint-linearization`):
Arbitrary-base `b^k` midpoint `b`-adic linearization of Dirichlet characters. -/
structure MidpointLinearizationInput : Prop where
  linearize :
    ∀ (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)),
      let n := k / 2
      let t := k - n
      ∃ c : ℤ,
        (DirichletCharacter.IsPrimitive χ → Nat.Coprime c.natAbs b) ∧
        ∀ (a u y : ℤ),
          (a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1 →
          χ ((a + ((b ^ t : ℕ) : ℤ) * y : ℤ) : ZMod (b ^ k)) =
            χ (a : ZMod (b ^ k)) *
              eAdd ((((c * u * y : ℤ) : ℂ)) / ((b ^ n : ℕ) : ℂ))

/-- Task 2 (`L-goldbach-vdp-block-selection`):
Exact top-digit & conductor block-selection vanishing law (`a * s ≢ c mod b`). -/
structure BlockSelectionInput : Prop where
  vanish :
    ∀ (b h : ℕ) (hb : 2 ≤ b) (hh : 2 ≤ h) (χ : DirichletCharacter ℂ (b ^ h)) (c : ℤ),
      (∀ z : ℤ,
        χ ((1 + ((b ^ (h - 1) : ℕ) : ℤ) * z : ℤ) : ZMod (b ^ h)) =
          eAdd (((c * z : ℤ) : ℂ) / (b : ℂ))) →
      ∀ (r : Fin h → ℕ) (a : ℕ), a < b → Nat.Coprime a b →
        ¬ ((b : ℤ) ∣ (a : ℤ) * (r ⟨h - 1, by omega⟩ : ℤ) - c) →
        fixedLowDigitInner b h r a χ = 0

/-- Task 3 (`L-goldbach-vdp-full-conductor-nonvanishing`):
Universal Galois-conjugate non-vanishing on allowed full-conductor blocks for all `b ≥ 3`. -/
structure FullConductorNonvanishingInput : Prop where
  nonvanish :
    ∀ (b h : ℕ) (hb : 3 ≤ b) (hh : 2 ≤ h) (χ : DirichletCharacter ℂ (b ^ h)) (c : ℤ),
      DirichletCharacter.IsPrimitive χ →
      (∀ z : ℤ,
        χ ((1 + ((b ^ (h - 1) : ℕ) : ℤ) * z : ℤ) : ZMod (b ^ h)) =
          eAdd (((c * z : ℤ) : ℂ) / (b : ℂ))) →
      ∀ (r : Fin h → ℕ) (a : ℕ), a < b → Nat.Coprime a b →
        Nat.Coprime (r ⟨h - 1, by omega⟩) b →
        ((b : ℤ) ∣ (a : ℤ) * (r ⟨h - 1, by omega⟩ : ℤ) - c) →
        fixedLowDigitInner b h r a χ ≠ 0

/-- Task 4 (`L-goldbach-vdp-transfer-op-asymptotic`):
Two-step transfer operator bound and `D_b(1/2) ≤ (2/π)(2 + log b)` implying `γ_b → 1/2`. -/
structure TransferOpAsymptoticInput : Prop where
  bound :
    ∀ (b : ℕ) (hb : 2 ≤ b),
      (∀ x : ℝ, oneStepTransfer b x ≤ oneStepTransfer b (1 / 2)) ∧
      oneStepTransfer b (1 / 2) ≤ (2 / Real.pi) * (2 + Real.log (b : ℝ)) ∧
      ∀ (C : ℝ), (∀ a < b, ∀ x : ℝ, twoStepTransfer b a x ≤ C) →
        ∀ (n : ℕ) (w : Fin n → ℕ),
          (∑ j ∈ Finset.range (b ^ n),
            ∏ i : Fin n,
              transferWeight b ((((b ^ i.1 * j : ℕ) : ℝ) / ((b ^ n : ℕ) : ℝ)) - ((w i : ℝ) / (b : ℝ)))) ≤
            C ^ (n / 2) * (oneStepTransfer b (1 / 2)) ^ (n % 2)

/-- Task 5 (`L-goldbach-vdp-top-row-l1-identity`):
Exact top-digit row linear-combination identity recovering the odd-character cotangent sum / `L(1, χ)`. -/
structure TopRowL1IdentityInput : Prop where
  identity :
    ∀ (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)),
      DirichletCharacter.IsPrimitive χ → DirichletCharacter.Odd χ →
      let H := b ^ k
      let unitsH := (Finset.range H).filter (fun x => Nat.Coprime x b)
      let unitsB := (Finset.range b).filter (fun l => Nat.Coprime l b)
      let U : ℕ → ℂ := fun l =>
        ((Nat.totient H : ℂ)⁻¹) *
          ∑ x ∈ unitsH,
            eAdd ((((l * (x / b ^ (k - 1)) : ℕ) : ℂ)) / (b : ℂ)) *
              starRingEnd ℂ (χ (x : ZMod H))
      let τ : ℂ :=
        ∑ x ∈ unitsH,
          starRingEnd ℂ (χ (x : ZMod H)) * eAdd ((x : ℂ) / (H : ℂ))
      let Scot : ℂ :=
        ((Real.pi : ℂ) / (H : ℂ)) *
          ∑ x ∈ unitsH,
            χ (x : ZMod H) *
              (((Real.cos (Real.pi * (x : ℝ) / (H : ℝ)) : ℝ) : ℂ) /
               ((Real.sin (Real.pi * (x : ℝ) / (H : ℝ)) : ℝ) : ℂ))
      (∑ l ∈ unitsB, U l / (1 - eAdd (-((l : ℂ) / (b : ℂ))))) =
        ((b : ℂ) * τ / (2 * (Real.pi : ℂ) * Complex.I * (Nat.totient H : ℂ))) * Scot

/-- Task 6 (`L-goldbach-vdp-b-adic-inverse-digit-step`):
Exact `b`-adic inverse mirror-digit factorization of `e(-c A⁻¹ Y / b^n)`. -/
structure BAdicInverseDigitStepInput : Prop where
  factorize :
    ∀ (b n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) (c h0 : ℤ) (a0 : ℕ), a0 < b →
      Nat.Coprime ((a0 : ℤ) + h0).natAbs b →
      ∀ (v0 : ℤ), (((a0 : ℤ) + h0 : ℤ) : ZMod b) * (v0 : ZMod b) = 1 →
      ∃ (φ : ∀ i : Fin (n - 1), (Fin (i.1 + 1) → ℕ) → ℕ → ℂ) (φtop : ℕ → ℂ),
        (∀ i pre z, ‖φ i pre z‖ = 1) ∧ (∀ z, ‖φtop z‖ = 1) ∧
        ∀ (a y : Fin n → ℕ), a ⟨0, by omega⟩ = a0 → (∀ i : Fin n, a i < b) → (∀ j : Fin n, y j < b) →
          let A : ℤ := h0 + ∑ i : Fin n, ((a i : ℤ) * ((b ^ i.1 : ℕ) : ℤ))
          let Y : ℤ := ∑ j : Fin n, ((y j : ℤ) * ((b ^ j.1 : ℕ) : ℤ))
          ∀ (u0 : ℤ), (A : ZMod (b ^ n)) * (u0 : ZMod (b ^ n)) = 1 →
            eAdd (-((((c * u0 * Y : ℤ) : ℂ)) / ((b ^ n : ℕ) : ℂ))) =
              φtop (y ⟨n - 1, by omega⟩) *
              ∏ i : Fin (n - 1),
                (φ i (fun t => a ⟨t.1, by have := t.2; have := i.2; omega⟩)
                    (y ⟨n - 2 - i.1, by have := i.2; omega⟩) *
                  eAdd ((((c * v0 * v0 * (a ⟨i.1 + 1, by have := i.2; omega⟩ : ℤ) *
                    (y ⟨n - 2 - i.1, by have := i.2; omega⟩ : ℤ) : ℤ) : ℂ)) / (b : ℂ)))

/-- Task 7 (`L-goldbach-vdp-pairing-step-contraction`):
Explicit single-step `b × b` pairing matrix contraction `‖Mx‖₂² ≤ (1 - Δ)‖x‖₂²`. -/
structure PairingStepContractionInput : Prop where
  contract :
    ∀ (b : ℕ) (hb : 2 ≤ b) (P Q : Fin b → ℝ) (v : ℤ),
      (∀ d, 0 ≤ P d) → (∀ z, 0 ≤ Q z) →
      (∑ d : Fin b, P d) = 1 → (∑ z : Fin b, Q z) = 1 →
      (∀ x : Fin b → ℂ,
        (∑ z : Fin b, ‖∑ d : Fin b, pairingMatrix b P Q v z d * x d‖ ^ 2) ≤
          ∑ d : Fin b, ‖x d‖ ^ 2) ∧
      ∀ (d1 d2 z1 z2 : Fin b) (x : Fin b → ℂ),
        (∑ z : Fin b, ‖∑ d : Fin b, pairingMatrix b P Q v z d * x d‖ ^ 2) ≤
          (1 - pairingStepDelta b P Q v d1 d2 z1 z2) * ∑ d : Fin b, ‖x d‖ ^ 2

/-- Task 8 (`L-goldbach-vdp-digit-pairing-master`):
Master Digit-by-Digit Pairing Inequality (Eq. 8). -/
structure DigitPairingMasterInput : Prop where
  master :
    ∀ (b m : ℕ) (hb : 2 ≤ b) (P Q : Fin m → Fin b → ℝ) (ρ : Fin m → ℝ) (v : ℤ),
      (∀ i d, 0 ≤ P i d) → (∀ i z, 0 ≤ Q i z) →
      (∀ i, (∑ d : Fin b, P i d) = 1) → (∀ i, (∑ z : Fin b, Q i z) = 1) →
      (∀ i, 0 ≤ ρ i) →
      (∀ (i : Fin m) (x : Fin b → ℂ),
        (∑ z : Fin b, ‖∑ d : Fin b, pairingMatrix b (P i) (Q i) v z d * x d‖ ^ 2) ≤
          (ρ i) ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2) →
      ∀ (φ : ∀ i : Fin m, (Fin i.1 → Fin b) → Fin b → ℂ)
        (fIn fOut : (Fin m → Fin b) → ℂ),
        (∀ i pre z, ‖φ i pre z‖ ≤ 1) → (∀ a, ‖fIn a‖ ≤ 1) → (∀ y, ‖fOut y‖ ≤ 1) →
        ‖∑ a : Fin m → Fin b, ∑ y : Fin m → Fin b,
          (((∏ i : Fin m, P i (a i) * Q i (y i)) : ℝ) : ℂ) *
            fIn a * fOut y *
            ∏ i : Fin m,
              (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
                eAdd ((((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ)) / (b : ℂ)))‖ ≤
          ∏ i : Fin m, ρ i

/-- Task 9 (`L-goldbach-vdp-missing-digit-and-sparse-cor`):
Sub-`√H` sparse-alphabet and missing-digit shifted primitive character power saving. -/
structure MissingDigitSparseCorInput : Prop where
  power_saving :
    ∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b),
      d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin b),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
          ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
            ‖∑ x ∈ digitAlphabetSet b k (by omega) a0 A,
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
              C * ((b ^ k : ℕ) : ℝ) ^ (-η) * ((digitAlphabetSet b k (by omega) a0 A).card : ℝ)

/-- Task 10 (`L-goldbach-vdp-fixed-digit-sum-cor`):
All-bases `b ≥ 2` interior fixed digit-sum layer shifted primitive character power saving. -/
structure FixedDigitSumCorInput : Prop where
  power_saving :
    ∀ (b : ℕ) (hb : 2 ≤ b) (ε : ℝ), 0 < ε → ε < ((b - 1 : ℕ) : ℝ) / 2 →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k m : ℕ) (hk : 4 ≤ k),
          ε * (k : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (((b - 1 : ℕ) : ℝ) - ε) * (k : ℝ) →
          ∀ (h0 : ℤ) (a0 : Fin b),
            Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
            ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
              ‖∑ x ∈ fixedDigitSumSet b k m a0,
                  starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
                C * ((b ^ k : ℕ) : ℝ) ^ (-η) * ((fixedDigitSumSet b k m a0).card : ℝ)

/-- Bundled interface aggregating all 10 community leaf lemmas for downstream assembly. -/
structure VdpAllInputs : Prop where
  midpoint : MidpointLinearizationInput
  blockSel : BlockSelectionInput
  nonvanish : FullConductorNonvanishingInput
  transferOp : TransferOpAsymptoticInput
  topRow : TopRowL1IdentityInput
  bAdicInv : BAdicInverseDigitStepInput
  stepContract : PairingStepContractionInput
  pairingMaster : DigitPairingMasterInput
  missingDigit : MissingDigitSparseCorInput
  fixedDigitSum : FixedDigitSumCorInput

end VilenkinDirichletPairing
