import Mathlib
import Conjectures.Goldbach.Vdp2KloostermanAndWeylCor
import Conjectures.Goldbach.VdpMissingDigitAndSparseCor
import Conjectures.Goldbach.Vdp2CompositeConductorWaring
-- Pairing lemmas adapted from worker astra_gb_sniper_1797093993_1 on Vdp2KloostermanAndWeylCor.
open Finset DigitsV VdpInv Conjectures.Goldbach
noncomputable section
namespace Mirror
variable {α : Type} {E : Finset α}
def permutes (E : Finset α) (l : α → α) := (∀ w ∈ E, l w ∈ E) ∧ Function.Involutive l
lemma perm_sum {l : α → α} (hl : permutes E l) {M : Type} [AddCommMonoid M] (f : α → M) :
    ∑ w ∈ E, f (l w) = ∑ w ∈ E, f w := by
  exact sum_bij' (fun w _ => l w) (fun w _ => l w) hl.1 hl.1 (fun w _ => hl.2 w)
    (fun w _ => hl.2 w) (fun _ _ => rfl)

def av (x y : ℂ) := (x+y)/2
lemma two (x y u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖av x y‖^2 + ‖av (u*x) (v*y)‖^2 ≤
    ‖x‖^2 + ‖y‖^2 - ‖v-u‖^2 / 16 * ‖x‖^2 := by
  have h := VdpProof.pair_loss ![1/2,1/2] ![u/2,v/2] ![x,y] 0 1 (by
    simp [VdpProof.en, Fin.sum_univ_two, norm_div, hu,hv]; norm_num)
  simp only [VdpProof.ev,VdpProof.en,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [show (1:ℂ)/2*(v/2)-1/2*(u/2) = (v-u)/2/2 by ring,
    show (1:ℂ)/2*x+1/2*y = av x y by unfold av; ring,
    show u/2*x+v/2*y = av (u*x) (v*y) by unfold av; ring] at h
  simp only [norm_div,norm_one,Complex.norm_ofNat,hu,hv] at h
  linarith only [h, mul_nonneg (sq_nonneg ‖v-u‖) (sq_nonneg ‖y‖)]

structure Step (α : Type) where
  l : α → α
  r : α → α
  p : α → ℂ
  loss : α → ℝ

structure Valid (E : Finset α) (s : Step α) : Prop where
  L : permutes E s.l
  R : permutes E s.r
  comm : ∀ w, s.l (s.r w) = s.r (s.l w)
  unit : ∀ w, ‖s.p w‖ = 1
  pos : ∀ w, 0 ≤ s.loss w
  bound : ∀ w, s.loss w ≤ 1
  gap : ∀ w, 2 * s.loss w ≤ ‖s.p (s.l w) - s.p w‖ ^ 2 / 16

def avg (s : Step α) (f : α → ℂ) (w : α) := av (f w) (f (s.l w))
def eig (s : Step α) (f : α → ℂ) := ∀ w, f (s.r w) = s.p w * f w
def fixedBy (s : Step α) (W : α → ℝ) := (∀ w, W (s.l w) = W w) ∧ (∀ w, W (s.r w) = W w)
lemma reduce {s : Step α} (hs : Valid E s) (f : α → ℂ) (hf : eig s f)
    (W : α → ℝ) (hw : ∀ w, 0 ≤ W w) (hi : fixedBy s W) :
    ∑ w ∈ E, W w * ‖avg s f w‖^2 ≤ ∑ w ∈ E, W w * (1 - s.loss w) * ‖f w‖^2 := by
  have h := sum_le_sum (s := E) (f := fun w => W w * ‖avg s f w‖^2 +
    W (s.r w) * ‖avg s f (s.r w)‖^2) (g := fun w =>
    2 * (W w * (1 - s.loss w) * ‖f w‖^2) + W (s.l w) * ‖f (s.l w)‖^2 - W w * ‖f w‖^2)
    (by
      intro w _
      unfold avg
      rw [hi.1, hi.2, hs.comm, hf w, hf (s.l w)]
      linarith only [mul_le_mul_of_nonneg_left
        (two (f w) (f (s.l w)) _ _ (hs.unit w) (hs.unit (s.l w))) (hw w),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hs.gap w)
          (sq_nonneg ‖f w‖)) (hw w)])
  rw [sum_add_distrib, perm_sum hs.R (fun w => W w * ‖avg s f w‖^2), sum_sub_distrib,
    sum_add_distrib, perm_sum hs.L (fun w => W w * ‖f w‖^2), ← mul_sum] at h
  linarith

def weight (S : ℕ → Step α) (m : ℕ) (w : α) := ∏ i ∈ range m, (1 - (S i).loss w)
structure Chain (E : Finset α) (S : ℕ → Step α) (q : ℝ) (m : ℕ) : Prop where
  ok : ∀ i < m, Valid E (S i)
  commute : ∀ i j, i < j → j < m → ∀ w, (S j).l ((S i).r w) = (S i).r ((S j).l w)
  phase : ∀ i j, i < j → j < m → ∀ w, (S i).p ((S j).l w) = (S i).p w
  fix : ∀ i j, i < j → j < m → fixedBy (S j) (S i).loss
  dense : ∀ i < m, ∑ w ∈ E, weight S (i+1) w ≤ q * ∑ w ∈ E, weight S i w

lemma decay {S : ℕ → Step α} {q : ℝ} {m : ℕ} (h : Chain E S q m) (hq : 0 ≤ q)
    (f : α → ℂ) (hf : ∀ i < m, eig (S i) f) (hn : ∀ w, ‖f w‖ ≤ 1) :
    ‖∑ w ∈ E, f w‖ ≤ Real.sqrt q ^ m * E.card := by
  have A (j : ℕ) (hj : j ≤ m) (g : α → ℂ) (hg : ∀ i < j, eig (S i) g) :
      ‖∑ w ∈ E, g w‖ ^ 2 ≤ E.card * ∑ w ∈ E, weight S j w * ‖g w‖ ^ 2 := by
    induction j generalizing g with
    | zero =>
      simp only [weight, range_zero, prod_empty, one_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq
    | succ j ih =>
      have v := h.ok j hj
      have eq : ∑ w ∈ E, avg (S j) g w = ∑ w ∈ E, g w := by
        unfold avg av
        rw [← sum_div, sum_add_distrib, perm_sum v.L]; ring
      rw [← eq]
      refine (ih (by omega) _ ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · intro i hi w
        unfold avg av
        rw [h.commute i j hi hj, hg i (by omega) w, hg i (by omega) ((S j).l w),
          h.phase i j hi hj]; ring
      · simp only [weight, prod_range_succ]
        apply reduce v g (hg j (by omega))
        · exact fun w => prod_nonneg fun i hi => sub_nonneg.mpr
            ((h.ok i (by have := mem_range.mp hi; omega)).bound w)
        · constructor
          · exact fun w => prod_congr rfl fun i hi => by rw [(h.fix i j (mem_range.mp hi) hj).1]
          · exact fun w => prod_congr rfl fun i hi => by rw [(h.fix i j (mem_range.mp hi) hj).2]
  have B (j : ℕ) (hj : j ≤ m) : ∑ w ∈ E, weight S j w ≤ q ^ j * E.card := by
    induction j with
    | zero => simp [weight]
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (h.dense j hj).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hq)
  apply le_of_sq_le_sq _ (by positivity)
  refine (A m le_rfl f hf).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, Real.sq_sqrt hq,
    show q ^ m * (E.card : ℝ)^2 = E.card * (q^m * E.card) by ring]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans (B m le_rfl)) (by positivity)
  intro w _
  exact mul_le_of_le_one_right (prod_nonneg fun i hi =>
    sub_nonneg.mpr ((h.ok i (mem_range.mp hi)).bound w)) (pow_le_one₀ (norm_nonneg _) (hn _))

end Mirror
end

open Mirror Finset DigitsV VdpInv S6
open scoped Classical
noncomputable section
namespace Arc
variable {b k L v : ℕ}
def mixed (F : ℕ → ℤ) (x y z t : ℕ) := F t - F y - F z + F x
def test (b k v : ℕ) (F : ℕ → ℤ) (L a : ℕ) :=
  ∀ (i j x y z t : ℕ) (u w : ℤ), L ≤ i → L ≤ j → k ≤ 2*j → k ≤ i+j+v+1 →
    (b:ℤ)^L ∣ (x:ℤ) - a →
    (y : ℤ) - x = (b:ℤ)^i*u → (z : ℤ)-x = (b:ℤ)^j*w → t+x=y+z →
    ((b:ℤ)^(k-1) ∣ mixed F x y z t) ∧
    (k ≤ i+j+v → (b:ℤ)^k ∣ mixed F x y z t) ∧
    (i+j+v+1=k → IsUnit (u : ZMod b) → IsUnit (w : ZMod b) →
      ¬(b:ℤ)^k ∣ mixed F x y z t)
def funE (N : ℕ) (α : ℝ) (F : ℕ → ℤ) (x : ℕ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((α : ℂ) * x) + ((F x : ℂ) / N)))
lemma normE (N : ℕ) (α : ℝ) (F : ℕ → ℤ) (x : ℕ) : ‖funE N α F x‖ = 1 := by
  unfold funE
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (α*x+F x/(N:ℝ))) using 3
  push_cast; ring
lemma ratio (N : ℕ) (α : ℝ) (F : ℕ → ℤ) (x y z t : ℕ) (h : t+x=y+z) :
    funE N α F t / funE N α F y = funE N α F z / funE N α F x * e N (mixed F x y z t) := by
  have hh : (t:ℂ)+x=y+(z:ℂ) := by exact_mod_cast h
  unfold funE e mixed
  rw [← Complex.exp_sub, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  push_cast
  rw [show (t:ℂ) = y+(z:ℂ)-x by linear_combination hh]
  ring
lemma sep (hb : 3 ≤ b) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, ¬(b:ℤ) ∣ z →
    δ ≤ ‖e b z - 1‖^2 := by
  letI : NeZero b := ⟨by omega⟩
  letI : Fact (1 < b) := ⟨by omega⟩
  let T := (univ : Finset (ZMod b)).erase 0
  let f := fun u : ZMod b => ‖ZMod.stdAddChar u - 1‖ ^ 2
  obtain ⟨u,hu,hmin⟩ := exists_min_image T f ⟨1,by simp [T]⟩
  refine ⟨f u,?_,fun z hz => ?_⟩
  · have h : ZMod.stdAddChar u ≠ 1 := by
      rw [ne_eq,← (ZMod.stdAddChar (N:=b)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff]
      exact (mem_erase.mp hu).1
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  · refine (hmin (z : ZMod b) (mem_erase.mpr ⟨mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz,mem_univ _⟩)).trans_eq ?_
    unfold f e
    rw [ZMod.stdAddChar_coe,mul_div_assoc]
lemma e_one (hb : 3 ≤ b) (z : ℤ) (h : (b:ℤ)^k ∣ z) : e (b^k) z = 1 := by
  rw [e_congr (by positivity) (y:=0) (by rw [Int.modEq_iff_dvd,zero_sub,dvd_neg,Nat.cast_pow]; exact h)]
  simp [e]
lemma e_gap (hb : 3 ≤ b) (hk : 1 ≤ k) {δ : ℝ} (hδ : ∀ z : ℤ, ¬(b:ℤ) ∣ z →
    δ ≤ ‖e b z - 1‖^2) (z : ℤ) (h : (b:ℤ)^(k-1) ∣ z) (h' : ¬(b:ℤ)^k ∣ z) :
    δ ≤ ‖e (b^k) z - 1‖^2 := by
  obtain ⟨t,rfl⟩ := h
  have ht : ¬(b:ℤ) ∣ t := by
    intro ht; apply h'
    conv_lhs => rw [show k = k-1+1 by omega,pow_succ]
    exact mul_dvd_mul_left _ ht
  rw [mul_comm,← Nat.cast_pow,e_scale b (by omega) t 1 _ _ (by omega),pow_one]
  exact hδ t ht

end Arc
end

open Mirror Finset DigitsV VdpInv S6
open scoped Classical
noncomputable section
namespace Arc
variable {b n : ℕ}
def flipD (d e : Fin b) (i : ℕ) (x : W b n) : W b n :=
  fun j => if j.val = i then Equiv.swap d e (x j) else x j
lemma flip_perm {A : Finset (Fin b)} {d e : Fin b} (hd : d ∈ A) (he : e ∈ A) (i : ℕ) :
    permutes (words A n) (flipD d e i) := by
  constructor
  · intro x hx
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
    rw [flipD,Equiv.swap_apply_def]
    split_ifs <;> first | assumption | exact h j
  · intro x; funext j; simp only [flipD]; split <;> simp
lemma commute {d e : Fin b} {i j : ℕ} (x : W b n) :
    flipD d e i (flipD d e j x) = flipD d e j (flipD d e i x) := by
  funext t; unfold flipD; split_ifs <;> rfl
def atD (d : Fin b) (x : W b n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else d
def inc (d e : Fin b) (x : W b n) (i : ℕ) : ℤ :=
  ((Equiv.swap d e (atD d x i)).val : ℤ) - (atD d x i).val
def N (a L : ℕ) (x : W b n) := a + b^L * S6.val x
lemma untouched (c d e : Fin b) {i j : ℕ} (hne : i ≠ j) (x : W b n) :
    atD c (flipD d e j x) i = atD c x i := by
  unfold atD; split <;> simp [flipD,hne]
lemma changeN (a L : ℕ) (d e : Fin b) (x : W b n) (i : ℕ) (hi : i < n) :
    (N a L (flipD d e i x) : ℤ) - N a L x = (b:ℤ)^(L+i) * inc d e x i := by
  unfold N S6.val
  push_cast
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, sum_eq_single_of_mem (⟨i,hi⟩ : Fin n)
    (mem_univ _) (by
      intro t _ ht
      have h : t.val ≠ i := fun he => ht (Fin.ext he)
      simp [flipD,h])]
  simp only [flipD,ite_true,inc,atD,dite_true,hi,pow_add]
  ring
lemma pinBound {A : Finset (Fin b)} {d : Fin b} (hd : d ∈ A) (i : ℕ) (hi : i < n)
    (F : W b n → ℝ) (hn : ∀ x, 0 ≤ F x) (hF : ∀ c ∈ A, ∀ x, F (flipD d c i x) = F x) :
    ∑ x ∈ words A n, F x ≤ (b:ℝ) * ∑ x ∈ words A n, if atD d x i = d then F x else 0 := by
  have eq (c) (hc : c ∈ A) :
      (∑ x ∈ words A n, if atD d x i = c then F x else 0) =
      ∑ x ∈ words A n, if atD d x i = d then F x else 0 := by
    rw [← perm_sum (flip_perm hd hc i) (fun x => if atD d x i = d then F x else 0)]
    refine sum_congr rfl fun x _ => ?_
    have h : atD d (flipD d c i x) i = d ↔ atD d x i = c := by
      simp only [atD,hi,dite_true,flipD,ite_true]
      rw [← (Equiv.swap d c).injective.eq_iff,Equiv.swap_apply_self,Equiv.swap_apply_left]
    simp only [hF c hc,h]
  have ha : (A.card : ℝ) ≤ b := by exact_mod_cast (by simpa using card_le_univ A : A.card ≤ b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sum_nonneg fun x _ => by split <;> simp [hn]))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_of_eq ?_
  calc
    _ = ∑ x ∈ words A n, ∑ c ∈ A, if atD d x i = c then F x else 0 := by
      refine sum_congr rfl fun x hx => ?_
      have hx' : atD d x i ∈ A := by simpa only [atD,hi,dite_true] using (mem_filter.mp hx).2 ⟨i,hi⟩
      simp [hx']
    _ = _ := by rw [sum_comm]; exact sum_congr rfl eq

def slot (m v L k : ℕ) (i : ℕ) := k-1-v-L-L-i
def step (k v L a : ℕ) (d e : Fin b) (ρ : ℝ) (f : W b n → ℂ) (i : ℕ) :
    Step (W b n) where
  l := flipD d e i
  r := flipD d e (slot n v L k i)
  p x := f (flipD d e (slot n v L k i) x) / f x
  loss x := if atD d x i = d ∧ atD d x (slot n v L k i) = d then ρ else 0
lemma cross (a L : ℕ) (d e : Fin b) (x : W b n) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hne : i ≠ j) :
    N a L (flipD d e j (flipD d e i x)) + N a L x =
    N a L (flipD d e i x) + N a L (flipD d e j x) := by
  have t := changeN a L d e (flipD d e i x) j hj
  unfold inc at t
  rw [untouched d d e hne.symm] at t
  have h := changeN a L d e x j hj
  unfold inc at h
  omega

end Arc
end

open Mirror Finset DigitsV VdpInv S6
open scoped Classical
noncomputable section
namespace Arc
variable {b : ℕ}
set_option maxHeartbeats 1600000 in
lemma master (hb : 3 ≤ b) {A : Finset (Fin b)} {d e : Fin b} (hd : d ∈ A) (he : e ∈ A)
    (hu : IsUnit (((e.val : ℤ)-d.val : ℤ) : ZMod b)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (k L a v m : ℕ), 1 ≤ k → 2*m + 2*L + 2*v ≤ k →
    ∀ (α : ℝ) (F : ℕ → ℤ), test b k v F L a →
    ‖∑ x ∈ words A (k-L), funE (b^k) α F (N a L x)‖ ≤ r^m * (A.card:ℝ)^(k-L) := by
  obtain ⟨δ,hδ,hδ'⟩ := sep hb
  let ρ := min (1/2) (δ/32)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := min_le_left _ _
  have hρδ : ρ ≤ δ/32 := min_le_right _ _
  have hb' : 3 ≤ (b:ℝ) := by exact_mod_cast hb
  let q := 1-ρ/(b:ℝ)^2
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hq' : q < 1 := sub_lt_self _ (by positivity)
  refine ⟨Real.sqrt q, Real.sqrt_pos.mpr hq, (Real.sqrt_lt hq.le one_pos.le).mpr (by linarith), ?_⟩
  intro k L a v m hk hm α F hF
  let n := k-L
  let f : W b n → ℂ := fun x => funE (b^k) α F (N a L x)
  let S := step k v L a d e ρ f
  let J := slot n v L k
  have hJ (i : ℕ) (hi : i < m) : m ≤ J i ∧ J i < n ∧ J i+i+v+2*L+1=k := by
    unfold J slot n; omega
  have hi' (i : ℕ) (hi : i < m) : i < n := by unfold n; omega
  have fn (x) : ‖f x‖ = 1 := normE _ _ _ _
  have fp (i x) : ‖(S i).p x‖ = 1 := by simp [S,step,norm_div,fn]
  have stepRel (i j : ℕ) (hij : i ≤ j) (hj : j < m) (x : W b n) :
      let X := N a L x
      let Y := N a L (flipD d e j x)
      let Z := N a L (flipD d e (J i) x)
      let T := N a L (flipD d e (J i) (flipD d e j x))
      let z := mixed F X Y Z T
      (S i).p (flipD d e j x) = (S i).p x * VdpInv.e (b^k) z ∧
      (b:ℤ)^(k-1) ∣ z ∧ (i < j → (b:ℤ)^k ∣ z) ∧
      (i=j → atD d x i = d → atD d x (J i) = d → ¬(b:ℤ)^k ∣ z) := by
    intro X Y Z T z
    obtain ⟨h₁,h₂,h₃⟩ := hJ i (by omega)
    have eq := cross a L d e x j (J i) (hi' j hj) h₂ (by omega)
    have H := hF (L+j) (L+J i) X Y Z T _ _ (by omega) (by omega) (by omega) (by omega)
      (by unfold X N; push_cast; rw [add_sub_cancel_left]; exact dvd_mul_right _ _)
      (changeN a L d e x j (hi' j hj)) (changeN a L d e x (J i) h₂) eq
    refine ⟨ratio _ _ _ _ _ _ _ eq,H.1,fun _ => H.2.1 (by omega),?_⟩
    intro h hx hy
    subst j
    apply H.2.2 (by omega)
    · simpa only [inc,hx,Equiv.swap_apply_left] using hu
    · simpa only [inc,hy,Equiv.swap_apply_left] using hu
  have away (i j : ℕ) (hij : i < j) (hj : j < m) (c : Fin b) (x : W b n)
      (t : ℕ) (ht : t=j ∨ t=J j) :
      (S i).loss (flipD d c t x) = (S i).loss x := by
    have h := hJ i (by omega)
    have h' := hJ j hj
    change (if atD d _ i = d ∧ atD d _ (J i) = d then ρ else 0) =
      (if atD d x i = d ∧ atD d x (J i) = d then ρ else 0)
    rw [untouched _ _ _ (by omega),untouched _ _ _ (by omega)]
  have chain : Chain (words A n) S q m := by
    constructor
    · intro i hi
      refine ⟨flip_perm hd he _,flip_perm hd he _, fun _ => commute _,fp i,?_,?_,?_⟩
      · intro x; simp only [S,step]; split <;> linarith
      · intro x; simp only [S,step]; split <;> linarith
      · intro x
        change 2 * (if atD d x i = d ∧ atD d x (J i) = d then ρ else 0) ≤
          ‖(S i).p (flipD d e i x) - (S i).p x‖^2 / 16
        split
        next h =>
          obtain ⟨eq,h₁,_,h₂⟩ := stepRel i i le_rfl hi x
          have g := e_gap hb hk hδ' _ h₁ (h₂ rfl h.1 h.2)
          rw [eq,← mul_sub_one, norm_mul,fp,one_mul]
          linarith
        next => rw [mul_zero]; positivity
    · intro i j _ _ w; exact commute _
    · intro i j hij hj x
      obtain ⟨eq,_,h',_⟩ := stepRel i j hij.le hj x
      exact eq.trans (by rw [e_one hb _ (h' hij),mul_one])
    · intro i j hij hj
      exact ⟨fun x => away i j hij hj e x j (Or.inl rfl),fun x => away i j hij hj e x _ (Or.inr rfl)⟩
    · intro i hi
      let W := weight S i
      have wn (x) : 0 ≤ W x := by
        refine prod_nonneg fun j _ => sub_nonneg.mpr ?_
        simp only [S,step]; split <;> linarith
      have wi (t : ℕ) (ht : t=i ∨ t=J i) (c : Fin b) (_ : c ∈ A) (x) :
          W (flipD d c t x) = W x :=
        prod_congr rfl fun j hj => by rw [away j i (mem_range.mp hj) hi c x t ht]
      have h1 := pinBound hd i (hi' i hi) W wn (wi i (.inl rfl))
      have h2 := pinBound hd (J i) (hJ i hi).2.1 (fun x => if atD d x i = d then W x else 0)
        (fun x => by split <;> simp [wn]) (by
          intro c hc x
          have := hJ i hi
          rw [wi _ (.inr rfl) c hc,untouched _ _ _ (by omega)])
      let G := fun x => if atD d x (J i) = d then (if atD d x i = d then W x else 0) else 0
      have gg : (∑ x ∈ words A n, W x) ≤ (b:ℝ)^2 * ∑ x ∈ words A n, G x := by
        rw [sq,mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have wg (x) : weight S (i+1) x = W x - ρ * G x := by
        rw [weight,prod_range_succ]
        change W x * (1 - if atD d x i = d ∧ atD d x (J i) = d then ρ else 0) = _
        unfold G; split_ifs <;> first | ring1 | tauto
      simp_rw [wg]
      rw [sum_sub_distrib,← mul_sum]
      change _ ≤ (1-ρ/(b:ℝ)^2) * ∑ x ∈ words A n, W x
      rw [sub_mul,one_mul,div_mul_eq_mul_div]
      apply sub_le_sub_left
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left gg hρ.le]
  have H := decay chain hq.le f (by
    intro i hi x
    change _ = f _ / f x * f x
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [fn]; exact one_ne_zero))]; rfl) (fun x => (fn x).le)
  rw [words_card,Nat.cast_pow] at H
  exact H

end Arc
end

open Mirror Finset DigitsV VdpInv S6
open scoped Classical
noncomputable section
namespace Arc
variable {b k : ℕ}
lemma mulOK {A : ℤ} (hA : IsUnit (A : ZMod b)) (M : ℤ) (s : ℕ) :
    (b:ℤ)^s ∣ A*M ↔ (b:ℤ)^s ∣ M := by
  by_cases h : s=0
  · simp [h]
  have hu : IsUnit (A : ZMod (b^s)) := by
    rw [DigitsV.unit,Nat.coprime_pow_right_iff (by omega)]; exact DigitsV.unit.mp hA
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul,hu.mul_right_eq_zero]
lemma crit (hb : 3 ≤ b) {M A B : ℤ} {l : ℕ} (hl : k ≤ l+1)
    (hA : IsUnit (A : ZMod b))
    (eq : ((A*M : ℤ) : ZMod (b^k)) = (((b:ℤ)^l*B : ℤ) : ZMod (b^k))) :
    (b:ℤ)^(k-1) ∣ M ∧ (k ≤ l → (b:ℤ)^k ∣ M) ∧
      (l+1=k → (B : ZMod b) ≠ 0 → ¬(b:ℤ)^k ∣ M) := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp eq
  rw [Nat.cast_pow] at h
  refine ⟨(mulOK hA _ _).mp ?_,fun he => (mulOK hA _ _).mp (h.dvd_iff.mpr ?_),?_⟩
  · exact (h.of_dvd (pow_dvd_pow _ (by omega : k-1 ≤ k))).dvd_iff.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
  · intro he hn hd
    have hh := h.dvd_iff.mp ((mulOK hA _ _).mpr hd)
    rw [← he,pow_succ] at hh
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((mul_dvd_mul_iff_left (by positivity : (b:ℤ)^l ≠ 0)).mp hh))
def Klo (N : ℕ) (β : ℤ) (x : ℕ) := β * ((x : ZMod N)⁻¹).val
lemma valChoice {L : ℕ} (p : ℕ) (z : ℤ) (h : ¬(p:ℤ)^L ∣ z) :
    ∃ (v : ℕ) (c : ℤ), v < L ∧ z=(p:ℤ)^v*c ∧ ¬ (p:ℤ) ∣ c := by
  induction L with
  | zero => simp at h
  | succ n ih =>
    by_cases hn : (p:ℤ)^n ∣ z
    · obtain ⟨c,rfl⟩ := hn
      refine ⟨n,c,by omega,rfl,fun h' => h ?_⟩
      rw [pow_succ]
      exact mul_dvd_mul_left _ h'
    · obtain ⟨v,c,hv,he,hc⟩ := ih hn
      exact ⟨v,c,by omega,he,hc⟩
lemma saveFinal (hb : 3 ≤ b) (D : ℕ) (hD : 0 < D)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ, r ^ (k/D) ≤
      C * ((b^k : ℕ) : ℝ) ^ (-η) := by
  have hl := Real.log_neg hr hr'
  have hB := Real.log_pos (by exact_mod_cast (by omega : 1 < b) : (1:ℝ) < b)
  refine ⟨Real.exp (-Real.log r), -Real.log r / (D * Real.log b),Real.exp_pos _,
    div_pos (neg_pos.mpr hl) (by positivity), fun k => ?_⟩
  rw [Nat.cast_pow,Real.rpow_def_of_pos (by positivity),Real.log_pow,← Real.exp_add,
    ← Real.exp_log (pow_pos hr _),Real.log_pow,Real.exp_le_exp]
  have ht : (k:ℝ)/D < ((k/D:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (k/D))
  calc
    _ ≤ -Real.log r + Real.log r * ((k:ℝ)/D) := by nlinarith
    _ = _ := by field_simp

end Arc
end
open Arc DigitsV S6 Finset VdpInv
-- Adapted from Arc.reciprocal in Vdp2KloostermanAndWeylCor.
set_option maxHeartbeats 1100000 in
lemma lowReciprocal {b k v : ℕ} (hb : 3 ≤ b) (hk : 4 ≤ k) (a : ℕ) (ha : a.Coprime b)
    (β : ℤ) (c : ℤ) (hc : ¬(b:ℤ) ∣ c) (hv : 2*β=(b:ℤ)^v*c) :
    test b k v (Klo (b^k) β) (v+1) a := by
  intro i j x y z t u w hi hj _ h hx hy hz he
  have e : (t:ℤ)+x=y+(z:ℤ) := by omega
  have hx' : (x : ZMod b) = a := by
    have hx := dvd_trans (dvd_pow_self (b:ℤ) (by omega : v+1 ≠ 0)) hx
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    push_cast at h'; exact sub_eq_zero.mp h'
  have hy' : (y : ZMod b) = a := by
    have h' := congrArg (fun q : ℤ => (q : ZMod b)) hy
    simpa [hx',zero_pow (by omega : i ≠ 0), sub_eq_zero] using h'
  have hz' : (z : ZMod b) = a := by
    have h' := congrArg (fun q : ℤ => (q : ZMod b)) hz
    simpa [hx',zero_pow (by omega : j ≠ 0), sub_eq_zero] using h'
  have ht' : (t : ZMod b) = a := by
    have h' := congrArg (fun q : ℤ => (q : ZMod b)) e
    simpa [hx',hy',hz'] using h'
  have ha' := (ZMod.isUnit_iff_coprime a b).mpr ha
  have un (d : ℕ) (hd : (d : ZMod b) = a) :
      (d : ZMod (b^k)) * ((d : ZMod (b^k))⁻¹).val = 1 := by
    letI : NeZero (b^k) := ⟨by positivity⟩
    rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit]
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),← ZMod.isUnit_iff_coprime,hd]
    exact ha'
  let A : ℤ := x*(y:ℤ)*z*t
  have ht : (b:ℤ)^(v+1) ∣ (t:ℤ)-x := by
    rw [show (t:ℤ)-x = ((y:ℤ)-x)+((z:ℤ)-x) by omega,hy,hz]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)
  obtain ⟨D,hD⟩ := ht
  let B : ℤ := (c*x+β*b*D)*u*w
  have hu : IsUnit (A : ZMod b) := by
    unfold A; push_cast; rw [hx',hy',hz',ht']; exact ((ha'.mul ha').mul ha').mul ha'
  have eq : A * mixed (Klo (b^k) β) x y z t ≡ (b:ℤ)^(i+j+v)*B [ZMOD ↑(b^k:ℕ)] := by
    have hh : (b:ℤ)^(i+j+v)*B = β*((y:ℤ)-x)*((z:ℤ)-x)*((x:ℤ)+t) := by
      have htx : (x:ℤ)+t = 2*x+(b:ℤ)^(v+1)*D := by omega
      rw [hy,hz,htx,pow_succ,pow_add,pow_add]
      unfold B
      linear_combination - (b:ℤ)^i * (b:ℤ)^j * u * w * x * hv
    rw [hh,← ZMod.intCast_eq_intCast_iff]
    unfold A mixed Klo
    push_cast
    have ee : (t:ZMod (b^k))+x=y+(z:ZMod (b^k)) := by rw [← Nat.cast_add, ← Nat.cast_add,he]
    linear_combination
      (β:ZMod (b^k))*x*y*z*un t ht' - (β:ZMod (b^k))*x*z*t*un y hy' -
      (β:ZMod (b^k))*x*y*t*un z hz' + (β:ZMod (b^k))*y*z*t*un x hx' -
      (β:ZMod (b^k))*x^2*ee
  obtain ⟨h1,h2,h3⟩ := crit hb h hu ((ZMod.intCast_eq_intCast_iff _ _ _).mpr eq)
  refine ⟨h1,h2,fun h' hu' hw => h3 h' ?_⟩
  unfold B
  push_cast
  simp only [ZMod.natCast_self,mul_zero,zero_mul,add_zero,hx']
  intro hzero
  exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (ha'.mul_left_eq_zero.mp (hu'.mul_left_eq_zero.mp (hw.mul_left_eq_zero.mp hzero))))

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Vdp2InverseSmallFrequencies : (∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d₁ d₂ : Fin b), d₁ ∈ A → d₂ ∈ A →
  Nat.Coprime ((d₁.val : ℤ) - d₂.val).natAbs b →
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 4 ≤ k → ∀ a₀ : Fin b, Nat.Coprime a₀.val b →
  let E := (Finset.range (b^k)).filter (fun x => x % b = a₀.val ∧
    ∀ j : Fin (k-1), (⟨(x / b^(j.val+1)) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ∈ A)
  let θ := fun x : ℕ => (ZMod.val ((x : ZMod (b^k))⁻¹) : ℝ) / ((b^k : ℕ) : ℝ)
  ∀ h : ℕ, 1 ≤ h → h ≤ b^(k/8) →
    ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) * (θ x : ℂ)))‖ ≤
      C * ((b^k : ℕ) : ℝ)^(-η) * (E.card : ℝ)) := by
  intro b hb A d e hd he hde
  obtain ⟨r,hr,hr',H⟩ := Arc.master hb he hd (DigitsV.unit.mpr hde)
  obtain ⟨C,η,hC,hη,hs⟩ := saveFinal hb 8 (by decide) r hr hr'
  refine ⟨C,η,hC,hη,?_⟩
  rintro (_|n) hk a ha
  · omega
  dsimp only
  intro h hpos hmax
  have nd : ¬(b:ℤ)^((n+1)/8+1) ∣ 2*(h:ℤ) := by
    have ht : 2*h < b^((n+1)/8+1) := by
      rw [pow_succ]
      nlinarith [show 0 < b^((n+1)/8) by positivity]
    intro hh
    exact (not_le.mpr ht) (Nat.le_of_dvd (by omega) (by exact_mod_cast hh))
  obtain ⟨v,c,hv,heq,hc⟩ := valChoice b _ nd
  let g := funE (b^(n+1)) 0 (Klo (b^(n+1)) h)
  have eq := firstWord b n (by omega) A a (fun _ => (1:ℂ))
  dsimp only at eq
  simp only [sum_const,nsmul_eq_mul,mul_one,words_card] at eq
  norm_cast at eq
  have bound : ‖∑ w ∈ words A n, g (a.val + b * S6.val w)‖ ≤
      r^((n+1)/8) * (A.card:ℝ)^n := by
    have blocks (s i j : ℕ) (h : s=i+j) (F : ℕ → ℂ) : (∑ w ∈ words A s, F (S6.val w)) =
        ∑ u ∈ words A i, ∑ w ∈ words A j, F (S6.val u + b^i*S6.val w) := by
      subst s; exact wordBlocks _ _ _ _
    rw [blocks n v (n-v) (by omega) (fun t => g (a.val + b*t))]
    refine (norm_sum_le _ _).trans ?_
    have per (u : Fin v → Fin b) :
        ‖∑ w ∈ words A (n-v), g (a.val + b*(S6.val u+b^v*S6.val w))‖ ≤
        r^((n+1)/8) * (A.card:ℝ)^(n-v) := by
      have hu : Nat.Coprime (a.val + b*S6.val u) b := by
        simpa using ha
      have hbound := H (n+1) (v+1) _ v ((n+1)/8) (by omega) (by omega) 0 _
        (lowReciprocal hb hk _ hu h c hc heq)
      rw [show n+1-(v+1) = n-v by omega] at hbound
      simp only [N] at hbound
      simp only [g,mul_add,← add_assoc,← mul_assoc,← pow_succ'] 
      exact hbound
    refine (sum_le_sum fun u _ => per u).trans ?_
    rw [sum_const,nsmul_eq_mul,words_card,Nat.cast_pow,mul_left_comm,← pow_add,
      Nat.add_sub_of_le (show v ≤ n by omega)]
  have fin := bound.trans (mul_le_mul_of_nonneg_right (hs (n+1)) (by positivity : 0 ≤ (A.card:ℝ)^n))
  rw [← Nat.cast_pow,← eq,← firstWord b n (by omega) A a g] at fin
  simpa only [Nat.add_sub_cancel,g,funE,Klo,Complex.ofReal_zero,zero_mul,zero_add,Int.cast_mul,
    Int.cast_natCast,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_assoc] using! fin
