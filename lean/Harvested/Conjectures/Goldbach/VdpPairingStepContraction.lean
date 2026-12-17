import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace VdpProof
open Finset
open scoped ComplexConjugate

theorem minor_le {b : ℕ} (a c : Fin b → ℂ) (i j : Fin b) :
    ‖a i * c j - a j * c i‖ ^ 2 ≤ (∑ d, ‖a d‖ ^ 2) * (∑ d, ‖c d‖ ^ 2) := by
  have sum_nn (f : Fin b → ℂ) : 0 ≤ ∑ d, ‖f d‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : i = j
  · subst j
    simpa using mul_nonneg (sum_nn a) (sum_nn c)
  have pair_le (f : Fin b → ℂ) :
      ‖f i‖ ^ 2 + ‖f j‖ ^ 2 ≤ ∑ d, ‖f d‖ ^ 2 := by
    have hs : ({i, j} : Finset (Fin b)) ⊆ univ := subset_univ _
    simpa only [sum_insert (show i ∉ ({j} : Finset (Fin b)) by simpa using h), sum_singleton]
      using sum_le_sum_of_subset_of_nonneg (f := fun d => ‖f d‖ ^ 2) hs
        (fun _ _ _ => sq_nonneg _)
  have ht := norm_sub_le (a i * c j) (a j * c i)
  rw [norm_mul, norm_mul] at ht
  calc
    _ ≤ (‖a i‖ * ‖c j‖ + ‖a j‖ * ‖c i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    _ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) * (‖c i‖ ^ 2 + ‖c j‖ ^ 2) := by
      linarith only [sq_nonneg (‖a i‖ * ‖c i‖ - ‖a j‖ * ‖c j‖)]
    _ ≤ _ := mul_le_mul (pair_le a) (pair_le c)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sum_nn a)


theorem rot (u v a c : ℂ) :
    ‖v*a-u*c‖^2 + ‖conj u*a + conj v*c‖^2 = (‖u‖^2+‖v‖^2)*(‖a‖^2+‖c‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    map_mul, map_add, map_sub, starRingEnd_self_apply]
  ring

theorem rot_det (u v a c e f : ℂ) :
    (v*a-u*c)*(conj u*e+conj v*f) - (v*e-u*f)*(conj u*a+conj v*c) =
      ((‖u‖^2+‖v‖^2 : ℝ) : ℂ)*(a*f-e*c) := by
  simp only [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj']
  ring


variable {b : ℕ}

def en (x : Fin b → ℂ) : ℝ := ∑ d, ‖x d‖^2

def ev (a x : Fin b → ℂ) : ℂ := ∑ d, a d * x d

theorem en_pos (x : Fin b → ℂ) : 0 ≤ en x := by
  unfold en
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem cs (a x : Fin b → ℂ) : ‖ev a x‖^2 ≤ en a * en x := by
  unfold ev en
  calc
    _ ≤ (∑ d, ‖a d * x d‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ d, ‖a d‖ * ‖x d‖)^2 := by simp only [norm_mul]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ (fun d => ‖a d‖) (fun d => ‖x d‖)

/-- Cancel the positive output energy after applying Cauchy-Schwarz to the rotated row. -/
theorem budget {U W T H X D : ℝ} (hu : 0 < U) (hw : 0 ≤ W) (hx : 0 ≤ X)
    (hh : H ≤ 1) (hs : W + T = U * H) (hc : U^2 ≤ T*X) (hd : U^2*D ≤ W*T) :
    D*X ≤ H*X - U := by
  have ht : T ≤ U := by nlinarith [mul_le_mul_of_nonneg_left hh hu.le]
  have hdu : U*D ≤ W := by
    apply le_of_mul_le_mul_left _ hu
    calc
      _ = U^2*D := by ring
      _ ≤ W*T := hd
      _ ≤ W*U := mul_le_mul_of_nonneg_left ht hw
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = U*D*X := by ring
    _ ≤ W*X := mul_le_mul_of_nonneg_right hdu hx
    _ = U*(H*X) - T*X := by rw [← mul_assoc, ← hs]; ring
    _ ≤ U*(H*X) - U^2 := sub_le_sub_left hc _
    _ = _ := by ring

/-- Rotate two rows so that one kills the input. The other accounts for both outputs. -/
theorem pair_loss (a c x : Fin b → ℂ) (i j : Fin b) (hh : en a + en c ≤ 1) :
    ‖a i*c j - a j*c i‖^2 * en x ≤
      (en a + en c) * en x - (‖ev a x‖^2 + ‖ev c x‖^2) := by
  let u := ev a x
  let v := ev c x
  let U := ‖u‖^2 + ‖v‖^2
  let w := fun d => v*a d - u*c d
  let t := fun d => conj u*a d + conj v*c d
  have hu : 0 ≤ U := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change _ ≤ _ - U
  rcases hu.eq_or_lt with he | he
  · rw [← he, sub_zero]
    apply mul_le_mul_of_nonneg_right _ (en_pos x)
    have h : en a * en c ≤ en a := mul_le_of_le_one_right (en_pos a) (by linarith [en_pos a])
    exact (minor_le a c i j).trans (h.trans (le_add_of_nonneg_right (en_pos c)))
  have hs : en w + en t = U * (en a + en c) := by
    unfold en
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun d _ => rot u v (a d) (c d)
  have ht : ev t x = (U : ℂ) := by
    change (∑ d, (conj u*a d + conj v*c d)*x d) = _
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    change conj u*u + conj v*v = ((‖u‖^2 + ‖v‖^2 : ℝ) : ℂ)
    rw [Complex.conj_mul', Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_pow]
  have hc := cs t x
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at hc
  apply budget he (en_pos w) (en_pos x) hh hs hc
  have hd := minor_le w t i j
  dsimp only [w,t] at hd
  rw [rot_det, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at hd
  exact hd

/-- The two selected rows pay the entire loss given by their squared minor. -/
theorem total (A : Fin b → Fin b → ℂ) (ha : ∑ z, en (A z) = 1)
    (x : Fin b → ℂ) (d1 d2 z1 z2 : Fin b) :
    (∑ z, ‖ev (A z) x‖^2) ≤
    (1 - ‖A z1 d1*A z2 d2 - A z1 d2*A z2 d1‖^2) * en x := by
  let loss := fun z => en (A z) * en x - ‖ev (A z) x‖^2
  have hl (z : Fin b) : 0 ≤ loss z := sub_nonneg.mpr (cs (A z) x)
  have hs : ∑ z, loss z = en x - ∑ z, ‖ev (A z) x‖^2 := by
    unfold loss
    rw [sum_sub_distrib, ← sum_mul, ha, one_mul]
  suffices h : ‖A z1 d1*A z2 d2 - A z1 d2*A z2 d1‖^2 * en x ≤ ∑ z, loss z by
    rw [hs] at h
    linarith only [h]
  by_cases hz : z1 = z2
  · subst z2
    rw [mul_comm (A z1 d1), sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sum_nonneg (fun z _ => hl z)
  have hsub (f : Fin b → ℝ) (hf : ∀ z, 0 ≤ f z) : f z1 + f z2 ≤ ∑ z, f z := by
    rw [← sum_pair (f:=f) hz]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)
  have hrows := hsub (fun z => en (A z)) (fun z => en_pos (A z))
  rw [ha] at hrows
  apply le_trans _ (hsub loss hl)
  unfold loss
  linarith only [pair_loss (A z1) (A z2) x d1 d2 hrows]

def M {b : ℕ} (P Q : Fin b → ℝ) (v : ℤ) (z d : Fin b) : ℂ :=
  ((Real.sqrt (P d * Q z) : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ)))

theorem norm_M {b : ℕ} {P Q : Fin b → ℝ} (v : ℤ)
    (hp : ∀ d, 0 ≤ P d) (hq : ∀ z, 0 ≤ Q z) (z d : Fin b) :
    ‖M P Q v z d‖ ^ 2 = P d * Q z := by
  have he : 2 * (Real.pi : ℂ) * Complex.I *
      (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ)) =
      ((2 * Real.pi * (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℝ) / b) : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [M, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg (hp d) (hq z))]

theorem det_M {b : ℕ} {P Q : Fin b → ℝ} (v : ℤ)
    (hp : ∀ d, 0 ≤ P d) (hq : ∀ z, 0 ≤ Q z) (d1 d2 z1 z2 : Fin b) :
    ‖M P Q v z1 d1 * M P Q v z2 d2 - M P Q v z1 d2 * M P Q v z2 d1‖ ^ 2 =
      P d1 * P d2 * Q z1 * Q z2 *
        ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((v * ((d1.1 : ℤ) - (d2.1 : ℤ)) * ((z1.1 : ℤ) - (z2.1 : ℤ)) : ℤ) : ℂ) /
          (b : ℂ)))‖ ^ 2 := by
  let t : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
          (((v * ((d1.1 : ℤ) - (d2.1 : ℤ)) * ((z1.1 : ℤ) - (z2.1 : ℤ)) : ℤ) : ℂ) / (b : ℂ))
  have h : M P Q v z1 d1 * M P Q v z2 d2 =
      (M P Q v z1 d2 * M P Q v z2 d1) * Complex.exp t := by
    unfold M t
    conv_rhs =>
      rw [mul_mul_mul_comm, mul_assoc _ _ (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    apply congrArg₂ (fun a b : ℂ => a * b)
    · simp only [Real.sqrt_mul (hp d1), Real.sqrt_mul (hp d2), Complex.ofReal_mul]
      ring
    · apply congrArg Complex.exp
      push_cast
      ring
  rw [h, ← mul_sub_one, norm_mul, mul_pow, norm_mul, mul_pow, norm_M v hp hq, norm_M v hp hq,
    norm_sub_rev (Complex.exp t) 1]
  unfold t
  ring

end VdpProof
end

open VdpProof

theorem Conjectures.Goldbach.VdpPairingStepContraction : (∀ (b : ℕ) (hb : 2 ≤ b) (P Q : Fin b → ℝ) (v : ℤ), (∀ d, 0 ≤ P d) → (∀ z, 0 ≤ Q z) → (∑ d : Fin b, P d) = 1 → (∑ z : Fin b, Q z) = 1 → let M : Fin b → Fin b → ℂ := fun z d => ((Real.sqrt (P d * Q z) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ))); (∀ x : Fin b → ℂ, (∑ z : Fin b, ‖∑ d : Fin b, M z d * x d‖ ^ 2) ≤ ∑ d : Fin b, ‖x d‖ ^ 2) ∧ ∀ (d1 d2 z1 z2 : Fin b), let Δ : ℝ := P d1 * P d2 * Q z1 * Q z2 * ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * ((d1.1 : ℤ) - (d2.1 : ℤ)) * ((z1.1 : ℤ) - (z2.1 : ℤ)) : ℤ) : ℂ) / (b : ℂ)))‖ ^ 2; ∀ x : Fin b → ℂ, (∑ z : Fin b, ‖∑ d : Fin b, M z d * x d‖ ^ 2) ≤ (1 - Δ) * ∑ d : Fin b, ‖x d‖ ^ 2) := by
  intro b hb P Q v hp hq hp1 hq1
  have ha : ∑ z, en (M P Q v z) = 1 := by
    simp only [en, norm_M v hp hq, ← Finset.sum_mul, hp1, one_mul, hq1]
  constructor
  · intro x
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun z _ => cs (M P Q v z) x)
    rw [← Finset.sum_mul, ha, one_mul] at h
    exact h
  · intro d1 d2 z1 z2 Δ x
    have h := total (M P Q v) ha x d1 d2 z1 z2
    rw [det_M v hp hq d1 d2 z1 z2] at h
    exact h
