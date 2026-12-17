import Mathlib

namespace DigitBound
open Finset

abbrev Word (b n : ℕ) := Fin n → Fin b

def push {b n : ℕ} (d : Fin b) (a : Word b n) : Word b (n+1) :=
  Fin.cons (α := fun _ => Fin b) d a

lemma words {b n : ℕ} {R : Type} [AddCommMonoid R] (f : Word b (n+1) → R) :
    (∑ a, f a) = ∑ d : Fin b, ∑ a : Word b n, f (push d a) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Fin b)).sum_comp f, Fintype.sum_prod_type]
  rfl

noncomputable def act {b n : ℕ} (T : Fin n → Fin b → Fin b → ℂ)
    (ψ : Fin n → Word b n → Fin b → ℂ) (x : Word b n → ℂ) (y : Word b n) : ℂ :=
  ∑ a : Word b n, (∏ i, ψ i a (y i) * T i (a i) (y i)) * x a

set_option maxHeartbeats 1500000 in
lemma tensor {b n : ℕ} (T : Fin n → Fin b → Fin b → ℂ) (ρ : Fin n → ℝ)
    (ψ : Fin n → Word b n → Fin b → ℂ)
    (hψ : ∀ i a z, ‖ψ i a z‖ ≤ 1)
    (hp : ∀ i a a' z, (∀ j, j < i → a j = a' j) → ψ i a z = ψ i a' z)
    (ht : ∀ i (u : Fin b → ℂ),
      (∑ z, ‖∑ d, T i d z * u d‖ ^ 2) ≤ (ρ i)^2 * ∑ d, ‖u d‖^2)
    (x : Word b n → ℂ) :
    (∑ y, ‖act T ψ x y‖ ^ 2) ≤ (∏ i, ρ i)^2 * ∑ a, ‖x a‖^2 := by
  classical
  induction n with
  | zero => simp [act, Word]
  | succ n ih =>
    let V := fun i : Fin n => T i.succ
    let P := fun (d : Fin b) (i : Fin n) (a : Word b n) => ψ i.succ (push d a)
    let X := fun (d : Fin b) (a : Word b n) => x (push d a)
    let Y := fun (d : Fin b) (y : Word b n) => act V (P d) (X d) y
    have hy (d : Fin b) :
        (∑ y, ‖Y d y‖^2) ≤ (∏ i : Fin n, ρ i.succ)^2 * ∑ a, ‖X d a‖^2 := by
      apply ih V (fun i => ρ i.succ) (P d) (fun i a z => hψ _ _ _) _ (fun i => ht i.succ)
      intro i a a' z h
      apply hp
      intro j hj
      cases j using Fin.cases with
      | zero => simp [push]
      | succ j => simpa [push] using h j (Fin.succ_lt_succ_iff.mp hj)
    have hact (z : Fin b) (y : Word b n) :
        act T ψ x (push z y) =
          ψ 0 (push z y) z * ∑ d, T 0 d z * Y d y := by
      unfold act
      rw [words, Finset.mul_sum]
      refine sum_congr rfl fun d _ => ?_
      dsimp only [Y,act,V,P,X]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [push, Fin.cons_zero, Fin.cons_succ]
      rw [hp 0 _ (push z y) z (fun j hj => (Nat.not_lt_zero j.val hj).elim)]
      simp only [push]
      ring
    have step (y : Word b n) :
        (∑ z, ‖act T ψ x (push z y)‖^2) ≤ (ρ 0)^2 * ∑ d, ‖Y d y‖^2 := by
      refine le_trans ?_ (ht 0 (fun d => Y d y))
      apply Finset.sum_le_sum
      intro z _
      rw [hact, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hψ _ _ _)) 2
    rw [words, Finset.sum_comm, Fin.prod_univ_succ, mul_pow, words (fun a => ‖x a‖^2)]
    refine (sum_le_sum (fun y _ => step y)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sum_le_sum (fun d _ => hy d)).trans_eq (Finset.mul_sum _ _ _).symm

noncomputable def weighted {b m : ℕ} (P : Fin m → Fin b → ℝ)
    (f : Word b m → ℂ) (a : Word b m) :=
  (∏ i, (Real.sqrt (P i (a i)) : ℂ)) * f a

lemma unit_ball {b m : ℕ} (P : Fin m → Fin b → ℝ) (f : Word b m → ℂ)
    (hn : ∀ i d, 0 ≤ P i d) (hm : ∀ i, ∑ d, P i d = 1) (hf : ∀ a, ‖f a‖ ≤ 1) :
    (∑ a, ‖weighted P f a‖^2) ≤ 1 := by
  have h : (∑ a : Word b m, ∏ i, P i (a i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Fin b) P]
    simp [hm]
  refine le_trans ?_ h.le
  refine sum_le_sum fun a _ => ?_
  unfold weighted
  rw [norm_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hf a)) 2).trans_eq ?_
  rw [norm_prod, ← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hn _ _)]

lemma bilinear {ι : Type} [Fintype ι] (u v : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hu : (∑ i, ‖u i‖^2) ≤ C^2) (hv : (∑ i, ‖v i‖^2) ≤ 1) :
    ‖∑ i, u i * v i‖ ≤ C := by
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul]
  apply le_of_sq_le_sq _ hC
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)).trans
    ((mul_le_mul hu hv (by positivity) (sq_nonneg _)).trans_eq (mul_one _))

end DigitBound
open DigitBound

theorem Conjectures.Goldbach.VdpDigitPairingMaster : (∀ (b m : ℕ) (hb : 2 ≤ b) (P Q : Fin m → Fin b → ℝ) (ρ : Fin m → ℝ) (v : ℤ), (∀ i d, 0 ≤ P i d) → (∀ i z, 0 ≤ Q i z) → (∀ i, (∑ d : Fin b, P i d) = 1) → (∀ i, (∑ z : Fin b, Q i z) = 1) → (∀ i, 0 ≤ ρ i) → (∀ (i : Fin m) (x : Fin b → ℂ), (∑ z : Fin b, ‖∑ d : Fin b, ((Real.sqrt (P i d * Q i z) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ))) * x d‖ ^ 2) ≤ (ρ i) ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2) → ∀ (φ : ∀ i : Fin m, (Fin i.1 → Fin b) → Fin b → ℂ) (fIn : (Fin m → Fin b) → ℂ) (fOut : (Fin m → Fin b) → ℂ), (∀ i pre z, ‖φ i pre z‖ ≤ 1) → (∀ a, ‖fIn a‖ ≤ 1) → (∀ y, ‖fOut y‖ ≤ 1) → ‖∑ a : Fin m → Fin b, ∑ y : Fin m → Fin b, (((∏ i : Fin m, P i (a i) * Q i (y i)) : ℝ) : ℂ) * fIn a * fOut y * ∏ i : Fin m, (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ) / (b : ℂ))))‖ ≤ ∏ i : Fin m, ρ i) := by
  classical
  intro b m _hb P Q ρ v hP hQ hP1 hQ1 hr ht φ f g hφ hf hg
  let E (d z : Fin b) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((v * (d.val : ℤ) * (z.val : ℤ) : ℤ) : ℂ) / (b : ℂ)))
  let T := fun (i : Fin m) (d z : Fin b) => (Real.sqrt (P i d * Q i z) : ℂ) * E d z
  let ψ := fun (i : Fin m) (a : Word b m) =>
    φ i (fun t => a ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩)
  have hp : ∀ i a a' z, (∀ j, j < i → a j = a' j) → ψ i a z = ψ i a' z := by
    intro i a a' z h
    have eq : (fun t : Fin i.val => a ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) =
        fun t : Fin i.val => a' ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩ := by
      funext t
      exact h _ t.isLt
    unfold ψ
    rw [eq]
  have hT := tensor T ρ ψ (fun i a z => hφ _ _ _) hp ht (weighted P f)
  have ho := hT.trans (mul_le_of_le_one_right (sq_nonneg _) (unit_ball P f hP hP1 hf))
  have res := bilinear _ _ _ (Finset.prod_nonneg (fun i _ => hr i)) ho (unit_ball Q g hQ hQ1 hg)
  refine le_trans (le_of_eq (congrArg norm ?_)) res
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold act
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  let p (i : Fin m) := (Real.sqrt (P i (a i)) : ℂ)
  let q (i : Fin m) := (Real.sqrt (Q i (y i)) : ℂ)
  have hpq (i : Fin m) : ((P i (a i) * Q i (y i) : ℝ) : ℂ) =
      (p i * q i) * (p i * q i) := by
    unfold p q
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hP _ _), ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (mul_nonneg (hP _ _) (hQ _ _))]
  have ht' (i : Fin m) : T i (a i) (y i) = p i * q i * E (a i) (y i) := by
    simp only [T,p,q,Real.sqrt_mul (hP i (a i)),Complex.ofReal_mul]
  rw [Complex.ofReal_prod]
  simp_rw [hpq, ht']
  simp only [weighted, Finset.prod_mul_distrib, ψ, E, p, q]
  ring
