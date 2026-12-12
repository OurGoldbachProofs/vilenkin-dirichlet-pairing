import VilenkinDirichletPairing.Upgrades

/-!
# Usage Examples (`使用例`) for `VilenkinDirichletPairing`

This file demonstrates how to invoke the formalized lemmas in downstream Lean 4 projects:

1. **`example_base10_binary_digits_sub_sqrtH`**:
   Ultra-sparse base-10 integers whose digits (above the lowest digit) lie in `{0, 1}`.
   Here `|E| = 2^(k-1) ≈ H^0.301 ≪ √H`, breaking the `√H` density wall of single-row `ℓ¹` bounds!
2. **`example_base3_missing_digit_two`**:
   Base-3 Cantor-like integers missing digit `2` (`A = {0, 1}`), breaking the single-row
   `ℓ¹` threshold `b ≥ 9`.
3. **`example_base2_central_fixed_digit_sum`**:
   Base-2 fixed Hamming-weight layers `k/4 ≤ popcount(x) ≤ 3k/4` (with fixed lowest bit `a0`
   and arbitrary integer shift `h0`), breaking the single-row `ℓ¹` threshold `b ≥ 28`.
4. **`example_base10_fixed_digit_sum`**:
   Base-10 interior fixed digit-sum layers `k ≤ s_10(x) ≤ 8k`.
5. **`example_cross_basis_uncertainty`**:
   Direct zero-input invocation of the unconditional cross-basis support uncertainty bound.
6. **Community Harvest Pattern**:
   See the commented template at the bottom showing how to construct `VdpAllInputs` once
   the 10 community tasks (`L-goldbach-vdp-*`) are solved on `https://www.goldbach.tech`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VilenkinDirichletPairing.Examples

/-- **Usage Example 1 (`使用例 1` — 突破 `√H` 密度壁垒)**:
In base `b = 10`, restrict all digits `1 ≤ j < k` to the binary alphabet `{0, 1}`.
Then `|E| = 2^(k - 1) ≪ √(10^k)`, yet every shifted primitive Dirichlet character
`χ mod 10^k` (`k ≥ 4`, `(a0 + h0, 10) = 1`) still enjoys a uniform relative power saving
`C * (10^k)^(-η)`. -/
theorem example_base10_binary_digits_sub_sqrtH (hAll : VdpAllInputs) :
    let A : Finset (Fin 10) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin 10),
        Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 10 →
        ∀ (χ : DirichletCharacter ℂ (10 ^ k)), DirichletCharacter.IsPrimitive χ →
          ‖∑ x ∈ digitAlphabetSet 10 k (by decide) a0 A,
              starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (10 ^ k)))‖ ≤
            C * ((10 ^ k : ℕ) : ℝ) ^ (-η) *
              ((digitAlphabetSet 10 k (by decide) a0 A).card : ℝ) := by
  intro A
  exact sparse_alphabet_shifted_char_power_saving hAll 10 (by decide) A
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp [A]) (by simp [A]) (by decide)

/-- **Usage Example 2 (`使用例 2` — 突破单行 `ℓ¹` 的 `b ≥ 9` 门槛)**:
In base `b = 3` (Cantor middle-third digits `{0, 1}`, missing digit `2`), every shifted
primitive character `χ mod 3^k` achieves relative power saving `C * (3^k)^(-η)`. -/
theorem example_base3_missing_digit_two (hAll : VdpAllInputs) :
    let A : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin 3),
        Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 3 →
        ∀ (χ : DirichletCharacter ℂ (3 ^ k)), DirichletCharacter.IsPrimitive χ →
          ‖∑ x ∈ digitAlphabetSet 3 k (by decide) a0 A,
              starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (3 ^ k)))‖ ≤
            C * ((3 ^ k : ℕ) : ℝ) ^ (-η) *
              ((digitAlphabetSet 3 k (by decide) a0 A).card : ℝ) := by
  intro A
  exact sparse_alphabet_shifted_char_power_saving hAll 3 (by decide) A
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp [A]) (by simp [A]) (by decide)

/-- **Usage Example 3 (`使用例 3` — 二进制固定汉明权重层，突破 `b ≥ 28` 门槛)**:
In base `b = 2`, on every fixed digit-sum (Hamming weight) layer `k / 4 ≤ m ≤ 3k / 4`,
every shifted primitive character `χ mod 2^k` (with odd `a0 + h0`) achieves uniform
relative power saving `C * (2^k)^(-η)`. -/
theorem example_base2_central_fixed_digit_sum (hAll : VdpAllInputs) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k m : ℕ) (hk : 4 ≤ k),
        (1 / 4 : ℝ) * (k : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) →
        ∀ (h0 : ℤ) (a0 : Fin 2),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 2 →
          ∀ (χ : DirichletCharacter ℂ (2 ^ k)), DirichletCharacter.IsPrimitive χ →
            ‖∑ x ∈ fixedDigitSumSet 2 k m a0,
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (2 ^ k)))‖ ≤
              C * ((2 ^ k : ℕ) : ℝ) ^ (-η) * ((fixedDigitSumSet 2 k m a0).card : ℝ) := by
  have h := fixed_digit_sum_shifted_char_power_saving hAll 2 (by decide) (1 / 4)
    (by norm_num) (by norm_num)
  rcases h with ⟨C, η, hC, hη, hbound⟩
  refine ⟨C, η, hC, hη, fun k m hk hlo hhi h0 a0 hcop χ hprim => ?_⟩
  have hhi' : (m : ℝ) ≤ (((2 - 1 : ℕ) : ℝ) - (1 / 4 : ℝ)) * (k : ℝ) := by
    have : (((2 - 1 : ℕ) : ℝ) - (1 / 4 : ℝ)) = (3 / 4 : ℝ) := by norm_num
    simpa [this] using hhi
  exact hbound k m hk hlo hhi' h0 a0 hcop χ hprim

/-- **Usage Example 4 (`使用例 4` — 十进制内部固定数字和层 `k ≤ s₁₀(x) ≤ 8k`)**:
In base `b = 10`, on every fixed decimal digit-sum layer `k ≤ m ≤ 8k`, shifted primitive
characters mod `10^k` enjoy uniform relative power saving `C * (10^k)^(-η)`. -/
theorem example_base10_fixed_digit_sum (hAll : VdpAllInputs) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k m : ℕ) (hk : 4 ≤ k),
        (1 : ℝ) * (k : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ (8 : ℝ) * (k : ℝ) →
        ∀ (h0 : ℤ) (a0 : Fin 10),
          Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 10 →
          ∀ (χ : DirichletCharacter ℂ (10 ^ k)), DirichletCharacter.IsPrimitive χ →
            ‖∑ x ∈ fixedDigitSumSet 10 k m a0,
                starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (10 ^ k)))‖ ≤
              C * ((10 ^ k : ℕ) : ℝ) ^ (-η) * ((fixedDigitSumSet 10 k m a0).card : ℝ) := by
  have h := fixed_digit_sum_shifted_char_power_saving hAll 10 (by decide) (1 : ℝ)
    (by norm_num) (by norm_num)
  rcases h with ⟨C, η, hC, hη, hbound⟩
  refine ⟨C, η, hC, hη, fun k m hk hlo hhi h0 a0 hcop χ hprim => ?_⟩
  have hhi' : (m : ℝ) ≤ (((10 - 1 : ℕ) : ℝ) - (1 : ℝ)) * (k : ℝ) := by
    have : (((10 - 1 : ℕ) : ℝ) - (1 : ℝ)) = (8 : ℝ) := by norm_num
    simpa [this] using hhi
  exact hbound k m hk hlo hhi' h0 a0 hcop χ hprim

/-- **Usage Example 5 (`使用例 5` — 跨基支撑不确定性原理，无外部依赖)**:
Unconditional direct usage of `cross_basis_support_uncertainty` inside any full-conductor
unitary block with coherence `μ` (zero community-input parameters required). -/
example (s_V s_D μ m_inf E : ℝ)
    (hE : 0 < E) (hsD : 0 ≤ s_D)
    (h1 : m_inf ^ 2 ≤ μ ^ 2 * s_V * E)
    (h2 : E ≤ s_D * m_inf ^ 2) :
    1 ≤ μ ^ 2 * s_V * s_D :=
  cross_basis_support_uncertainty s_V s_D μ m_inf E hE hsD h1 h2

/-- **Usage Example 6 (`使用例 6 — V2` 全实轴 Fourier 扭曲与混合模 `q · 10^k`)**:
On base-10 binary-digit integers `{0, 1}`, every real frequency twist `e(α x)` (uniform in
`α : ℝ`) and every hybrid primitive character `ψ_q(x) * χ̄_{10^k}(x + h0)` (`q ≪ (10^k)^(2η - ε)`)
enjoys uniform power saving. -/
theorem example_v2_base10_archimedean_and_hybrid (hV2 : VdpV2Inputs) :
    let A : Finset (Fin 10) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin 10),
        Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 10 →
        ∀ (χ : DirichletCharacter ℂ (10 ^ k)), DirichletCharacter.IsPrimitive χ →
          let E := digitAlphabetSet 10 k (by decide) a0 A
          (∀ (α : ℝ),
            ‖∑ x ∈ E, eAdd ((α : ℂ) * (x : ℂ)) *
              starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (10 ^ k)))‖ ≤
              C * ((10 ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧
          (∀ (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q),
            DirichletCharacter.IsPrimitive ψ →
            ‖∑ x ∈ E, ψ (x : ZMod q) *
              starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (10 ^ k)))‖ ≤
              C * Real.sqrt (q : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) := by
  intro A
  exact hV2.archHybrid.archimedean_and_hybrid 10 (by decide) A
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp [A]) (by simp [A]) (by decide)

/-- **Usage Example 7 (`使用例 7 — V2` 突破 `√H` 的十进制 `{0, 1}` 数字 Kloosterman 和)**:
For `|E| = 2^(k-1) ≪ √(10^k)`, the twisted modular-inverse exponential sum
`∑_{x ∈ E} e(α x + β x⁻¹ / 10^k)` decays as `O((10^k)^(-η) |E|)` uniformly in `α ∈ ℝ`. -/
theorem example_v2_base10_kloosterman (hV2 : VdpV2Inputs) :
    let A : Finset (Fin 10) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 4 ≤ k) (a0 : Fin 10), Nat.Coprime a0.1 10 →
        ∀ (β : ℤ), Nat.Coprime β.natAbs 10 → ∀ (α : ℝ),
          let E := digitAlphabetSet 10 k (by decide) a0 A
          ‖∑ x ∈ E, eAdd (((α : ℂ) * (x : ℂ)) +
              (((β * (ZMod.val ((x : ZMod (10 ^ k))⁻¹) : ℤ) : ℤ) : ℂ) / ((10 ^ k : ℕ) : ℂ)))‖ ≤
            C * ((10 ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ) := by
  intro A
  exact hV2.klooWeyl.kloosterman 10 (by decide) A
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp [A]) (by simp [A]) (by decide)

/-- **Usage Example 8 (`使用例 8 — V2` 十进制 Zeckendorf 无相邻 `11` Markov 移位)**:
Base-10 integers with digits in `{0, 1}` and no adjacent `"11"` (Hausdorff dimension
`log₁₀ φ ≈ 0.209 ≪ 0.5`) still achieve uniform power saving on all shifted primitive characters
mod `10^k`. -/
theorem example_v2_base10_zeckendorf (hV2 : VdpV2Inputs) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (k : ℕ) (hk : 6 ≤ k) (h0 : ℤ) (a0 : Fin 10),
        Nat.Coprime ((a0.1 : ℤ) + h0).natAbs 10 →
        ∀ (χ : DirichletCharacter ℂ (10 ^ k)), DirichletCharacter.IsPrimitive χ →
          let E := zeckendorfDigitSet 10 k a0
          ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (10 ^ k)))‖ ≤
            C * ((10 ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ) :=
  hV2.histMarkov.zeckendorf_markov 10 (by decide)

/-!
## Community Harvest Template (`社区成果收割模板`)

Once the 10 community tasks (`L-goldbach-vdp-*`) are proved on `https://www.goldbach.tech`
and archived in `goldbach-proofs`, drop a `Harvest.lean` file with:

```lean
import VilenkinDirichletPairing.Upgrades
-- import the 10 proved community modules from goldbach-proofs

namespace VilenkinDirichletPairing

theorem vdpAllInputs_proved : VdpAllInputs :=
  { midpoint      := ⟨goldbach_vdp_midpoint_linearization⟩
    blockSel      := ⟨goldbach_vdp_block_selection⟩
    nonvanish     := ⟨goldbach_vdp_full_conductor_nonvanishing⟩
    transferOp    := ⟨goldbach_vdp_transfer_op_asymptotic⟩
    topRow        := ⟨goldbach_vdp_top_row_l1_identity⟩
    bAdicInv      := ⟨goldbach_vdp_b_adic_inverse_digit_step⟩
    stepContract  := ⟨goldbach_vdp_pairing_step_contraction⟩
    pairingMaster := ⟨goldbach_vdp_digit_pairing_master⟩
    missingDigit  := ⟨goldbach_vdp_missing_digit_and_sparse_cor⟩
    fixedDigitSum := ⟨goldbach_vdp_fixed_digit_sum_cor⟩ }

-- Zero-input corollary (strictly `[propext, Classical.choice, Quot.sound]`):
theorem base10_binary_digits_unconditional :=
  Examples.example_base10_binary_digits_sub_sqrtH vdpAllInputs_proved

end VilenkinDirichletPairing
```
-/

end VilenkinDirichletPairing.Examples
