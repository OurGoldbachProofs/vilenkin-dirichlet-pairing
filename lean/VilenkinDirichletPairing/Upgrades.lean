import VilenkinDirichletPairing.Assembly

/-!
# V2 Upgrades (`L-goldbach-vdp2-*`): Universal `b`-adic `C²` Pairing, `L²×L²` Bilinear Bound,
  Composite-Base Multiplicative Waring, and Non-Independent Digital Measures

This module extends the V1 toolkit (`Interfaces.lean` / `Assembly.lean`) without altering
any V1 declarations. All 6 V2 community leaf tasks are represented as typed `Prop` structures
(zero `sorry`, zero custom axioms) matching `tasks/vdp2-tasks.json` verbatim:

1. `L2BilinearMasterInput` (`L-goldbach-vdp2-l2-bilinear-master`)
2. `ShiftedC2FactorizationInput` (`L-goldbach-vdp2-shifted-c2-factorization`)
3. `ArchimedeanHybridCorInput` (`L-goldbach-vdp2-archimedean-hybrid-cor`)
4. `KloostermanWeylSubgroupCorInput` (`L-goldbach-vdp2-kloosterman-and-weyl-cor`)
5. `CompositeConductorWaringInput` (`L-goldbach-vdp2-composite-conductor-waring`)
6. `HistogramAndMarkovCorInput` (`L-goldbach-vdp2-histogram-and-markov-cor`)

It also proves pure-Mathlib assembly theorems gluing V2 with V1:
- `digitPairingMaster_of_l2`: derives the V1 `L∞` Master Pairing Inequality directly from V2-1.
- `digit_pairing_l2_uniform_contraction`: glues Task 7 and V2-1 into an explicit `L²×L²`
  exponential Frobenius contraction bound for arbitrary unbounded weights `fIn, fOut`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VilenkinDirichletPairing

/-- Digital set with unconstrained lowest digit (all `k` base-`b` digits restricted to `A`). -/
def unconstrainedDigitAlphabetSet (b k : ℕ) (hb : 0 < b) (A : Finset (Fin b)) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    ∀ j : Fin k, ⟨baseDigit b j.1 x, Nat.mod_lt _ hb⟩ ∈ A)

/-- Digital set with allowed unit lowest-digit set `A0` and higher digits in `A`. -/
def unitAlphabetSet (b k : ℕ) (hb : 0 < b) (A0 A : Finset (Fin b)) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    ⟨x % b, Nat.mod_lt _ hb⟩ ∈ A0 ∧
    ∀ j : Fin (k - 1), ⟨baseDigit b (j.1 + 1) x, Nat.mod_lt _ hb⟩ ∈ A)

/-- Exact fixed base-`b` digit-histogram layer (permutation orbit of the upper `k - 1` digits). -/
def fixedDigitHistogramSet (b k : ℕ) (a0 : Fin b) (cnt : Fin b → ℕ) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    x % b = a0.1 ∧
    ∀ d : Fin b,
      ((Finset.range (k - 1)).filter (fun j => baseDigit b (j + 1) x = d.1)).card = cnt d)

/-- Base-`b` Zeckendorf (no-adjacent-`11`) Markov digital shift with fixed lowest digit `a0`. -/
def zeckendorfDigitSet (b k : ℕ) (a0 : Fin b) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    x % b = a0.1 ∧
    (∀ j : Fin (k - 1), baseDigit b (j.1 + 1) x ≤ 1) ∧
    (∀ j : Fin (k - 2), ¬ (baseDigit b (j.1 + 1) x = 1 ∧ baseDigit b (j.1 + 2) x = 1)))

/-- V2-1 (`L-goldbach-vdp2-l2-bilinear-master`):
Exact weighted `L²(P) × L²(Q)` bilinear Master Digit-by-Digit Pairing Inequality. -/
structure L2BilinearMasterInput : Prop where
  master_l2 :
    ∀ (b m : ℕ) (hb : 2 ≤ b) (P Q : Fin m → Fin b → ℝ) (ρ : Fin m → ℝ) (v : ℤ),
      (∀ i d, 0 ≤ P i d) → (∀ i z, 0 ≤ Q i z) →
      (∀ i, (∑ d : Fin b, P i d) = 1) → (∀ i, (∑ z : Fin b, Q i z) = 1) →
      (∀ i, 0 ≤ ρ i) →
      (∀ (i : Fin m) (x : Fin b → ℂ),
        (∑ z : Fin b, ‖∑ d : Fin b, pairingMatrix b (P i) (Q i) v z d * x d‖ ^ 2) ≤
          (ρ i) ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2) →
      ∀ (φ : ∀ i : Fin m, (Fin i.1 → Fin b) → Fin b → ℂ)
        (fIn fOut : (Fin m → Fin b) → ℂ),
        (∀ i pre z, ‖φ i pre z‖ ≤ 1) →
        ‖∑ a : Fin m → Fin b, ∑ y : Fin m → Fin b,
          (((∏ i : Fin m, P i (a i) * Q i (y i)) : ℝ) : ℂ) *
            fIn a * fOut y *
            ∏ i : Fin m,
              (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
                eAdd ((((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ)) / (b : ℂ)))‖ ≤
          (∏ i : Fin m, ρ i) *
            Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) *
            Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2)

/-- V2-2 (`L-goldbach-vdp2-shifted-c2-factorization`):
Universal `ν`-shifted `b`-adic `C²` mirror-digit factorization. -/
structure ShiftedC2FactorizationInput : Prop where
  factorize_c2 :
    ∀ (b n L ν : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hgap : L + ν + 1 ≤ n)
      (Ψ : ℤ → ℤ) (v0 h0 : ℤ) (aPre : Fin L → ℕ),
      (∀ j : Fin L, aPre j < b) →
      let A0 : ℤ := h0 + ∑ j : Fin L, (aPre j : ℤ) * ((b ^ j.1 : ℕ) : ℤ)
      (∀ (s : ℕ), L ≤ s → ∀ (u z : ℤ),
        ((b ^ L : ℕ) : ℤ) ∣ (u - A0) →
        ((b ^ (s + ν + 1) : ℕ) : ℤ) ∣
          (Ψ (u + ((b ^ s : ℕ) : ℤ) * z) - Ψ u - ((b ^ (s + ν) : ℕ) : ℤ) * v0 * z)) →
      let m := n - L - ν
      ∃ (fTop : (Fin n → ℕ) → (Fin (L + ν) → ℕ) → ℂ)
        (φ : ∀ i : Fin m, (Fin (L + i.1) → ℕ) → ℕ → ℂ),
        (∀ a ytop, ‖fTop a ytop‖ = 1) ∧ (∀ i pre z, ‖φ i pre z‖ = 1) ∧
        ∀ (a y : Fin n → ℕ),
          (∀ j : Fin L, a ⟨j.1, by have := j.2; omega⟩ = aPre j) →
          (∀ i : Fin n, a i < b) → (∀ j : Fin n, y j < b) →
          let A : ℤ := h0 + ∑ i : Fin n, (a i : ℤ) * ((b ^ i.1 : ℕ) : ℤ)
          let Y : ℤ := ∑ j : Fin n, (y j : ℤ) * ((b ^ j.1 : ℕ) : ℤ)
          eAdd (((Ψ A * Y : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ)) =
            fTop a (fun j => y ⟨m + j.1, by have := j.2; omega⟩) *
            ∏ i : Fin m,
              (φ i (fun t => a ⟨t.1, by have := t.2; have := i.2; omega⟩)
                  (y ⟨m - 1 - i.1, by have := i.2; omega⟩) *
                eAdd ((((v0 * (a ⟨L + i.1, by have := i.2; omega⟩ : ℤ) *
                  (y ⟨m - 1 - i.1, by have := i.2; omega⟩ : ℤ) : ℤ) : ℂ)) / (b : ℂ)))

/-- V2-3 (`L-goldbach-vdp2-archimedean-hybrid-cor`):
Uniform real-frequency Archimedean twist `sup_α` and hybrid-modulus `ψ_q * χ_{b^k}` saving. -/
structure ArchimedeanHybridCorInput : Prop where
  archimedean_and_hybrid :
    ∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b),
      d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin b),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
          ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
            let E := digitAlphabetSet b k (by omega) a0 A
            (∀ (α : ℝ),
              ‖∑ x ∈ E, eAdd ((α : ℂ) * (x : ℂ)) *
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
                C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧
            (∀ (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q),
              DirichletCharacter.IsPrimitive ψ →
              ‖∑ x ∈ E, ψ (x : ZMod q) *
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
                C * Real.sqrt (q : ℝ) * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ))

/-- V2-4 (`L-goldbach-vdp2-kloosterman-and-weyl-cor`):
Sub-`√H` digital Kloosterman sums, unconstrained root-excised polynomial Weyl sums mod `p^k`,
and subgroup exponential sums `e(β g^x / p^k)`. -/
structure KloostermanWeylSubgroupCorInput : Prop where
  kloosterman :
    ∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b),
      d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 4 ≤ k) (a0 : Fin b), Nat.Coprime a0.1 b →
          ∀ (β : ℤ), Nat.Coprime β.natAbs b → ∀ (α : ℝ),
            let E := digitAlphabetSet b k (by omega) a0 A
            ‖∑ x ∈ E, eAdd (((α : ℂ) * (x : ℂ)) +
                (((β * (ZMod.val ((x : ZMod (b ^ k))⁻¹) : ℤ) : ℤ) : ℂ) / ((b ^ k : ℕ) : ℂ)))‖ ≤
              C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)
  polynomial_weyl :
    ∀ (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : Finset (Fin p)),
      2 ≤ A.card →
      ∀ (f : Polynomial ℤ),
        (∃ j : ℕ, 2 ≤ j ∧ ¬ ((p : ℤ) ∣ ((j * (j - 1) : ℕ) : ℤ) * f.coeff j)) →
        ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
          ∀ (k : ℕ) (hk : 4 ≤ k) (α : ℝ),
            let E := unconstrainedDigitAlphabetSet p k (by omega) A
            ‖∑ x ∈ E, eAdd (((α : ℂ) * (x : ℂ)) +
                (((f.eval (x : ℤ) : ℤ) : ℂ) / ((p ^ k : ℕ) : ℂ)))‖ ≤
              C * ((p ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)
  subgroup_exp :
    ∀ (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : Finset (Fin p)),
      2 ≤ A.card →
      ∀ (g : ℤ), ((p : ℤ) ∣ (g - 1)) → ¬ (((p ^ 2 : ℕ) : ℤ) ∣ (g - 1)) →
        ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
          ∀ (k : ℕ) (hk : 6 ≤ k) (β : ℤ), Nat.Coprime β.natAbs p → ∀ (α : ℝ),
            let E := unconstrainedDigitAlphabetSet p k (by omega) A
            ‖∑ x ∈ E, eAdd (((α : ℂ) * (x : ℂ)) +
                (((β * g ^ x : ℤ) : ℂ) / ((p ^ k : ℕ) : ℂ)))‖ ≤
              C * ((p ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)

/-- V2-5 (`L-goldbach-vdp2-composite-conductor-waring`):
All-conductors `d | b^k` bound and Composite-Base Multiplicative Digital Waring Theorem. -/
structure CompositeConductorWaringInput : Prop where
  all_conductors_and_waring :
    ∀ (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b)) (d1 d2 : Fin b),
      d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b →
      A0.Nonempty → (∀ a0 ∈ A0, Nat.Coprime a0.1 b) →
      (∀ (χ : DirichletCharacter ℂ b), χ ≠ 1 →
        ∃ a1 ∈ A0, ∃ a2 ∈ A0, χ (a1.1 : ZMod b) ≠ χ (a2.1 : ZMod b)) →
      (∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)), χ ≠ 1 →
          let E := unitAlphabetSet b k (by omega) A0 A
          ‖∑ x ∈ E, χ (x : ZMod (b ^ k))‖ ≤
            C * ((DirichletCharacter.conductor χ : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧
      (∃ (s0 : ℕ), 1 ≤ s0 ∧
        ∀ (s : ℕ), s0 ≤ s → ∀ (k : ℕ) (hk : 1 ≤ k) (c : ZMod (b ^ k)), IsUnit c →
          let E := unitAlphabetSet b k (by omega) A0 A
          let count := (Finset.univ.filter (fun tup : Fin s → {x // x ∈ E} =>
            (∏ i : Fin s, ((tup i).1 : ZMod (b ^ k))) = c)).card
          |(count : ℝ) - ((E.card : ℝ) ^ s / (Nat.totient (b ^ k) : ℝ))| ≤
            (1 / 2) * ((E.card : ℝ) ^ s / (Nat.totient (b ^ k) : ℝ)))

/-- V2-6 (`L-goldbach-vdp2-histogram-and-markov-cor`):
Exact fixed digit-histogram layers (permutation orbits) and Zeckendorf Markov shifts. -/
structure HistogramAndMarkovCorInput : Prop where
  fixed_histogram :
    ∀ (b : ℕ) (hb : 2 ≤ b) (ε : ℝ), 0 < ε → ∀ (d1 d2 : Fin b),
      Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b →
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 4 ≤ k) (cnt : Fin b → ℕ),
          (∑ d : Fin b, cnt d) = k - 1 →
          ε * (k : ℝ) ≤ (cnt d1 : ℝ) → ε * (k : ℝ) ≤ (cnt d2 : ℝ) →
          ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
            ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
              let E := fixedDigitHistogramSet b k a0 cnt
              ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
                C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)
  zeckendorf_markov :
    ∀ (b : ℕ) (hb : 2 ≤ b),
      ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
        ∀ (k : ℕ) (hk : 6 ≤ k) (h0 : ℤ) (a0 : Fin b),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
          ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
            let E := zeckendorfDigitSet b k a0
            ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
              C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)

/-- Bundled V2 upgrade interface aggregating all 6 V2 community leaf lemmas. -/
structure VdpV2Inputs : Prop where
  l2Master : L2BilinearMasterInput
  shiftedC2 : ShiftedC2FactorizationInput
  archHybrid : ArchimedeanHybridCorInput
  klooWeyl : KloostermanWeylSubgroupCorInput
  compWaring : CompositeConductorWaringInput
  histMarkov : HistogramAndMarkovCorInput

/-- Pure-Mathlib reduction: the V2 `L² × L²` Bilinear Master Inequality strictly implies
the V1 `L∞` Master Digit-by-Digit Pairing Inequality (`DigitPairingMasterInput`). -/
theorem digitPairingMaster_of_l2 (hL2 : L2BilinearMasterInput) : DigitPairingMasterInput := by
  refine ⟨fun b m hb P Q ρ v hP_nn hQ_nn hP_sum hQ_sum hρ_nn hOp φ fIn fOut hφ hfIn hfOut => ?_⟩
  have hmain := hL2.master_l2 b m hb P Q ρ v hP_nn hQ_nn hP_sum hQ_sum hρ_nn hOp φ fIn fOut hφ
  have hProdP_sum : ∑ a : Fin m → Fin b, ∏ i : Fin m, P i (a i) = 1 := by
    rw [← Fintype.prod_sum (fun i d => P i d)]
    simp [hP_sum]
  have hProdQ_sum : ∑ y : Fin m → Fin b, ∏ i : Fin m, Q i (y i) = 1 := by
    rw [← Fintype.prod_sum (fun i z => Q i z)]
    simp [hQ_sum]
  have hL2In : Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) ≤ 1 := by
    have hle : ∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2 ≤ 1 := by
      calc
        ∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2
            ≤ ∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * 1 := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hp : 0 ≤ ∏ i : Fin m, P i (a i) :=
                Finset.prod_nonneg fun i _ => hP_nn i (a i)
              have hf : ‖fIn a‖ ^ 2 ≤ 1 := by
                have h1 := hfIn a
                have h0 : 0 ≤ ‖fIn a‖ := norm_nonneg _
                nlinarith
              exact mul_le_mul_of_nonneg_left hf hp
        _ = 1 := by simpa using hProdP_sum
    calc
      Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hL2Out : Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2) ≤ 1 := by
    have hle : ∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2 ≤ 1 := by
      calc
        ∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2
            ≤ ∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * 1 := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hq : 0 ≤ ∏ i : Fin m, Q i (y i) :=
                Finset.prod_nonneg fun i _ => hQ_nn i (y i)
              have hf : ‖fOut y‖ ^ 2 ≤ 1 := by
                have h1 := hfOut y
                have h0 : 0 ≤ ‖fOut y‖ := norm_nonneg _
                nlinarith
              exact mul_le_mul_of_nonneg_left hf hq
        _ = 1 := by simpa using hProdQ_sum
    calc
      Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hρ_prod_nn : 0 ≤ ∏ i : Fin m, ρ i := Finset.prod_nonneg fun i _ => hρ_nn i
  have hsqrtIn_nn : 0 ≤ Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) :=
    Real.sqrt_nonneg _
  have hsqrtOut_nn : 0 ≤ Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2) :=
    Real.sqrt_nonneg _
  have hmul : (∏ i : Fin m, ρ i) *
      Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) *
      Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2) ≤
      ∏ i : Fin m, ρ i := by
    have h1 : (∏ i : Fin m, ρ i) *
        Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) ≤
        ∏ i : Fin m, ρ i := by
      simpa using mul_le_mul_of_nonneg_left hL2In hρ_prod_nn
    have h2 := mul_le_mul h1 hL2Out hsqrtOut_nn hρ_prod_nn
    simpa using h2
  exact le_trans hmain hmul

/-- Glued V2 exponential `L² × L²` bilinear contraction theorem:
combines Task 7 (Frobenius `2×2` minor contraction) and V2-1 (`L² × L²` master pairing)
for arbitrary unbounded weights `fIn, fOut`. -/
theorem digit_pairing_l2_uniform_contraction
    (hStep : PairingStepContractionInput) (hL2 : L2BilinearMasterInput)
    (b m : ℕ) (hb : 2 ≤ b)
    (P Q : Fin m → Fin b → ℝ) (v : ℤ) (Δ0 : ℝ)
    (hΔ0_le : Δ0 ≤ 1)
    (hP_nn : ∀ i d, 0 ≤ P i d) (hQ_nn : ∀ i z, 0 ≤ Q i z)
    (hP_sum : ∀ i, (∑ d : Fin b, P i d) = 1) (hQ_sum : ∀ i, (∑ z : Fin b, Q i z) = 1)
    (hMargin : ∀ i : Fin m, ∃ d1 d2 z1 z2 : Fin b,
      Δ0 ≤ pairingStepDelta b (P i) (Q i) v d1 d2 z1 z2)
    (φ : ∀ i : Fin m, (Fin i.1 → Fin b) → Fin b → ℂ)
    (fIn fOut : (Fin m → Fin b) → ℂ)
    (hφ : ∀ i pre z, ‖φ i pre z‖ ≤ 1) :
    ‖∑ a : Fin m → Fin b, ∑ y : Fin m → Fin b,
      (((∏ i : Fin m, P i (a i) * Q i (y i)) : ℝ) : ℂ) *
        fIn a * fOut y *
        ∏ i : Fin m,
          (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
            eAdd ((((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ)) / (b : ℂ)))‖ ≤
      (Real.sqrt (1 - Δ0)) ^ m *
        Real.sqrt (∑ a : Fin m → Fin b, (∏ i : Fin m, P i (a i)) * ‖fIn a‖ ^ 2) *
        Real.sqrt (∑ y : Fin m → Fin b, (∏ i : Fin m, Q i (y i)) * ‖fOut y‖ ^ 2) := by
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
    hL2.master_l2 b m hb P Q (fun _ => Real.sqrt (1 - Δ0)) v
      hP_nn hQ_nn hP_sum hQ_sum hρ_nn hOp φ fIn fOut hφ
  simpa [Finset.prod_const, Finset.card_fin] using hbound

end VilenkinDirichletPairing
