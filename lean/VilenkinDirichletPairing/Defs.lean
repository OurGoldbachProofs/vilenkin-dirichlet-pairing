import Mathlib

/-!
# Vilenkin–Dirichlet Cross-Basis & Digit-by-Digit Pairing: Core Definitions

This module defines the reusable objects for the arbitrary-base `b^k` Vilenkin–Dirichlet
cross-basis and digit-by-digit pairing lemma:
- `eAdd`: standard additive character `e(z) = exp(2πi z)`.
- `baseDigit`: the `j`-th base-`b` digit `(x / b^j) % b`.
- `vilenkinChar`: the base-`b` Vilenkin–Chrestenson character `V_r(x)`.
- `fixedLowDigitInner`: the fixed-lowest-digit Vilenkin–Dirichlet cross-basis sum.
- `transferWeight`, `oneStepTransfer`, `twoStepTransfer`: arbitrary-base Bourgain-style
  transfer operator objects yielding `γ_b = 1/2 - (1/4) log_b C_b → 1/2`.
- `pairingMatrix`: the single-step `b × b` bilinear digit-pairing matrix
  `M_{z,d} = √(P(d) Q(z)) e(v d z / b)`.
- `digitAlphabetSet` and `fixedDigitSumSet`: concrete digital-constraint subsets of `[0, b^k)`.

All definitions are pure Mathlib (Lean `v4.36.0`, Mathlib `fc4f59e5`) with zero custom axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VilenkinDirichletPairing

/-- Standard complex additive character `e(z) = exp(2πi z)`. -/
noncomputable def eAdd (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

/-- The `j`-th base-`b` digit of `x : ℕ` (with leading zeros automatically padded). -/
def baseDigit (b j x : ℕ) : ℕ :=
  (x / b ^ j) % b

/-- Base-`b` digit sum of the lowest `k` digits of `x`. -/
def digitSumBase (b k x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, baseDigit b j x

/-- The base-`b` Vilenkin–Chrestenson character `V_r(x) = e(∑_{j<h} r_j x_j / b)`. -/
noncomputable def vilenkinChar (b h : ℕ) (r : Fin h → ℕ) (x : ℕ) : ℂ :=
  eAdd (∑ j : Fin h, (((r j * baseDigit b j.1 x : ℕ) : ℂ) / (b : ℂ)))

/-- Fixed-lowest-digit fiber `x ≡ a (mod b)` inside `[0, b^h)`. -/
def fixedLowDigitFiber (b h a : ℕ) : Finset ℕ :=
  (Finset.range (b ^ h)).filter (fun x => x % b = a)

/-- Unnormalized Vilenkin–Dirichlet cross-basis inner product on the fiber `x ≡ a (mod b)`. -/
noncomputable def fixedLowDigitInner (b h : ℕ) (r : Fin h → ℕ) (a : ℕ)
    (χ : DirichletCharacter ℂ (b ^ h)) : ℂ :=
  ∑ x ∈ fixedLowDigitFiber b h a,
    vilenkinChar b h r x * starRingEnd ℂ (χ (x : ZMod (b ^ h)))

/-- Single-step base-`b` Dirichlet-kernel modulus `g_b(u) = |(1/b) ∑_{d<b} e(d u)|`. -/
noncomputable def transferWeight (b : ℕ) (u : ℝ) : ℝ :=
  ‖((b : ℂ)⁻¹) * ∑ d ∈ Finset.range b, eAdd ((d : ℂ) * (u : ℂ))‖

/-- One-step base-`b` transfer sum `D_b(x) = ∑_{j<b} g_b((x + j)/b)`. -/
noncomputable def oneStepTransfer (b : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b, transferWeight b ((x + (j : ℝ)) / (b : ℝ))

/-- Two-step base-`b` transfer sum `F_{b,a}(x) = ∑_{j<b} g_b((x + j - a)/b) D_b((x + j)/b)`. -/
noncomputable def twoStepTransfer (b a : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b,
    transferWeight b ((x + (j : ℝ) - (a : ℝ)) / (b : ℝ)) *
      oneStepTransfer b ((x + (j : ℝ)) / (b : ℝ))

/-- Single-step `b × b` bilinear digit-pairing matrix
`M_{z,d} = √(P(d) Q(z)) e(v d z / b)`. -/
noncomputable def pairingMatrix (b : ℕ) (P Q : Fin b → ℝ) (v : ℤ) (z d : Fin b) : ℂ :=
  ((Real.sqrt (P d * Q z) : ℝ) : ℂ) *
    eAdd ((((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ)) / (b : ℂ))

/-- Explicit Frobenius 2×2 minor contraction margin
`Δ = P(d1) P(d2) Q(z1) Q(z2) |1 - e(v(d1 - d2)(z1 - z2)/b)|²`. -/
noncomputable def pairingStepDelta (b : ℕ) (P Q : Fin b → ℝ) (v : ℤ)
    (d1 d2 z1 z2 : Fin b) : ℝ :=
  P d1 * P d2 * Q z1 * Q z2 *
    ‖(1 : ℂ) - eAdd ((((v * ((d1.1 : ℤ) - (d2.1 : ℤ)) * ((z1.1 : ℤ) - (z2.1 : ℤ)) : ℤ) : ℂ)) / (b : ℂ))‖ ^ 2

/-- Digital-alphabet subset of `[0, b^k)` with fixed lowest digit `a0` and digits `1 ≤ j < k`
restricted to `A ⊆ Fin b` (covers missing-one-digit sets and sub-`√H` sparse alphabets such as
`{0, 1}` in base `b = 10`). -/
def digitAlphabetSet (b k : ℕ) (hb : 0 < b) (a0 : Fin b) (A : Finset (Fin b)) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    x % b = a0.1 ∧
    ∀ j : Fin (k - 1), ⟨baseDigit b (j.1 + 1) x, Nat.mod_lt _ hb⟩ ∈ A)

/-- Fixed base-`b` digit-sum layer `{0 ≤ x < b^k : x % b = a0, ∑_{j<k} x_j = m}`. -/
def fixedDigitSumSet (b k m : ℕ) (a0 : Fin b) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x =>
    x % b = a0.1 ∧ digitSumBase b k x = m)

end VilenkinDirichletPairing
