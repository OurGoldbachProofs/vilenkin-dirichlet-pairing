import Mathlib
import Conjectures.Goldbach.VdpMidpointLinearization
import Conjectures.Goldbach.VdpBAdicInverseDigitStep
import Conjectures.Goldbach.VdpPairingStepContraction
import Conjectures.Goldbach.VdpDigitPairingMaster

open Finset Conjectures.Goldbach
noncomputable section
namespace DigitsV

abbrev W (b n : ℕ) := Fin n → Fin b
variable {b m k n : ℕ}
def num (a : W b n) := ∑ i, (a i).val * b ^ i.val
def lo (d : Fin b) (a : W b m) : W b (m+1) := Fin.cons d a
def hi (d : Fin b) (a : W b m) : W b (m+1) :=
  Fin.snoc (α := fun _ => Fin b) (fun i => a i.rev) d
def mass (P : Fin b → ℝ) (a : W b n) := ∏ i, P (a i)
def twist (χ : DirichletCharacter ℂ (b^k)) (h : ℤ) (z : ℕ) :=
  starRingEnd ℂ (χ (((z : ℤ) + h : ℤ) : ZMod (b^k)))

lemma unit {z : ℤ} : IsUnit (z : ZMod b) ↔ z.natAbs.Coprime b := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm]

lemma delta (hb : 2 ≤ b) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, IsUnit (z : ZMod b) →
    δ ≤ ‖(1 : ℂ) - VdpInv.e b z‖ ^ 2 := by
  let _ : NeZero b := ⟨by omega⟩
  let _ : Fact (1 < b) := ⟨hb⟩
  let f := fun u : (ZMod b)ˣ => ‖(1 : ℂ) - ZMod.stdAddChar (u : ZMod b)‖ ^ 2
  obtain ⟨u, _, hu⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f u, ?_, fun z h => ?_⟩
  · have h : ZMod.stdAddChar (u : ZMod b) ≠ 1 := by
      rw [ne_eq, ← (ZMod.stdAddChar (N := b)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff]
      exact Units.ne_zero u
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))
  · refine (hu h.unit (mem_univ _)).trans_eq ?_
    unfold f VdpInv.e
    rw [h.unit_spec, ZMod.stdAddChar_coe, mul_div_assoc]

def Good (P : Fin b → ℝ) (r : ℝ) := ∀ (v : ℤ), IsUnit (v : ZMod b) →
    ∀ x : Fin b → ℂ, (∑ z, ‖∑ d, ((Real.sqrt (P d * P z) : ℝ) : ℂ) *
      VdpInv.e b (v * d.val * (z.val : ℤ)) * x d‖ ^ 2) ≤ r ^ 2 * ∑ d, ‖x d‖ ^ 2

lemma contraction (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (P : Fin b → ℝ), (∀ d, 0 ≤ P d) →
      (∑ d, P d) = 1 → ∀ (d e : Fin b), s ≤ P d → s ≤ P e →
      ((d.val : ℤ) - e.val).natAbs.Coprime b → Good P r := by
  obtain ⟨δ, hd, hδ⟩ := delta hb
  let r := Real.sqrt (max (1 / 4) (1 - s ^ 4 * δ))
  have ht : 0 < max ((1 : ℝ) / 4) (1 - s ^ 4 * δ) := lt_max_of_lt_left (by norm_num)
  refine ⟨r, Real.sqrt_pos.mpr ht, ?_, ?_⟩
  · exact (Real.sqrt_lt ht.le one_pos.le).mpr (max_lt (by norm_num) (by
      have h := show 0 < s ^ 4 * δ by positivity
      linarith))
  intro P hP h1 d e hd' he' hc v hv x
  have hu := unit.mpr hc
  have hz := hδ (v * ((d.val : ℤ) - e.val) * ((d.val : ℤ) - e.val)) (by
    simp only [Int.cast_mul]; exact (hv.mul hu).mul hu)
  refine ((VdpPairingStepContraction b hb P P v hP hP h1 h1).2 d e d e x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold r
  rw [Real.sq_sqrt ht.le]
  refine le_trans ?_ (le_max_right _ _)
  apply sub_le_sub_left
  have hdp := hs.trans_le hd'
  have hep := hs.trans_le he'
  unfold VdpInv.e at hz
  rw [show s ^ 4 = s * s * s * s by ring]
  exact mul_le_mul (by gcongr) hz hd.le (by positivity)

lemma numLo (d : Fin b) (a : W b m) : num (lo d a) = d.val + b * num a := by
  unfold num lo
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
  exact congrArg (d.val + ·) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

lemma numApp (a : W b n) (y : W b m) :
    num (Fin.append a y) = num a + b ^ n * num y := by
  unfold num
  rw [Fin.sum_univ_add, mul_sum]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

lemma invExists (hb : 2 ≤ b) (hn : 0 < n) {z : ℤ} (hz : IsUnit (z : ZMod b)) :
    ∃ u : ℤ, (z : ZMod (b^n)) * (u : ZMod (b^n)) = 1 := by
  let _ : NeZero (b^n) := ⟨by positivity⟩
  have h : IsUnit (z : ZMod (b^n)) := by
    rw [unit, Nat.coprime_pow_right_iff hn]
    exact unit.mp hz
  refine ⟨((z : ZMod (b^n))⁻¹).val, ?_⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ h]

lemma hiRev (d : Fin b) (a : W b m) (i : Fin m) :
    hi d a ⟨m + 1 - 2 - i.val, by omega⟩ = a i := by
  have h : (⟨m + 1 - 2 - i.val, by omega⟩ : Fin (m+1)) = i.rev.castSucc := by
    ext
    simp [Fin.rev]
    omega
  rw [h]
  simp [hi]

lemma front (a : W b m) (d : Fin b) (i : Fin m) :
    (fun t : Fin (i.val + 1) => (lo d a ⟨t.val, by omega⟩).val) =
      Fin.cons (α := fun _ => ℕ) d.val (fun j : Fin i.val => (a ⟨j.val, by omega⟩).val) := by
  funext t
  cases t using Fin.cases with
  | zero => simp [lo]
  | succ j =>
    change (lo d a (Fin.succ ⟨j.val, by omega⟩)).val = _
    rw [lo, Fin.cons_succ, Fin.cons_succ]

lemma twistMid (χ : DirichletCharacter ℂ (b^k)) (c h u : ℤ) (t : ℕ)
    (mid : ∀ (a u y : ℤ), (a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1 →
      χ ((a + ((b ^ t : ℕ) : ℤ) * y : ℤ) : ZMod (b ^ k)) =
      χ (a : ZMod (b ^ k)) * VdpInv.e (b^n) (c*u*y))
    (A Y : W b n) (hu : ((h + num A : ℤ) : ZMod (b^n)) * (u : ZMod (b^n)) = 1) :
    twist χ h (num A + b^t * num Y) = twist χ h (num A) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((c*u*(num Y : ℤ) : ℤ) : ℂ) / ((b^n : ℕ) : ℂ))) := by
  unfold twist
  rw [Nat.cast_add, Nat.cast_mul, show (num A : ℤ) + (b^t : ℕ) * (num Y : ℤ) + h =
    h + num A + (b^t : ℕ) * (num Y : ℤ) by ring, mid _ _ _ hu, map_mul, add_comm h]
  unfold VdpInv.e
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀,
    map_intCast, map_natCast, mul_neg, neg_mul]

set_option maxHeartbeats 900000 in
lemma paired (hb : 2 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1) (P : Fin b → ℝ)
    (hP : ∀ d, 0 ≤ P d) (h1 : ∑ d, P d = 1) (r : ℝ) (hr : 0 ≤ r) (hg : Good P r)
    (χ : DirichletCharacter ℂ (b^k)) (hp : χ.IsPrimitive) (h : ℤ) (d z : Fin b)
    (hd : IsUnit (((d.val : ℤ) + h : ℤ) : ZMod b))
    (f g : W b m → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (hg' : ∀ y, ‖g y‖ ≤ 1) :
    ‖∑ a : W b m, ∑ y : W b m, ((mass P a * mass P y : ℝ) : ℂ) * f a * g y *
      twist χ h (num (lo d a) + b^(k-(m+1)) * num (hi z y))‖ ≤ r ^ m := by
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨v, hv⟩ := invExists hb (by decide : 0 < 1) hd
  rw [pow_one] at hv
  have hvu : IsUnit (v : ZMod b) := isUnit_of_mul_isUnit_right (hv ▸ isUnit_one : IsUnit
    ((((d.val : ℤ) + h : ℤ) : ZMod b) * (v : ZMod b)))
  have mid := VdpMidpointLinearization b k hb (by omega) χ
  dsimp only at mid
  rw [hm] at mid
  obtain ⟨c,hc,hmid⟩ := mid
  obtain ⟨φ, top, hφ, ht, part⟩ := VdpBAdicInverseDigitStep b (m+1) hb hn c h d.val
    d.isLt (unit.mp hd) v hv
  let ψ := fun (i : Fin m) (p : Fin i.val → Fin b) (w : Fin b) =>
    φ i (Fin.cons (α := fun _ => ℕ) d.val (fun j => (p j).val)) w.val
  let F := fun a : W b m => f a * twist χ h (num (lo d a))
  let G := fun y : W b m => g y * top z.val
  have hv' : IsUnit ((c*v*v : ℤ) : ZMod b) := by
    rw [Int.cast_mul, Int.cast_mul]; exact ((unit.mpr (hc hp)).mul hvu).mul hvu
  have hF (a) : ‖F a‖ ≤ 1 := by
    unfold F twist
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (χ.norm_le_one _)
  have hG (y) : ‖G y‖ ≤ 1 := by simpa [G, norm_mul, ht] using hg' y
  have H := VdpDigitPairingMaster b m hb (fun _ => P) (fun _ => P) (fun _ => r) (c*v*v)
    (fun _ => hP) (fun _ => hP) (fun _ => h1) (fun _ => h1) (fun _ => hr)
    (fun _ => hg _ hv') ψ F G (fun _ _ _ => (hφ _ _ _).le) hF hG
  rw [prod_const, card_univ, Fintype.card_fin] at H
  refine le_trans (le_of_eq (congrArg norm ?_)) H
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  have ha : IsUnit ((h + num (lo d a) : ℤ) : ZMod b) := by
    rw [numLo]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, add_zero, add_comm (h : ZMod b)]
    simpa only [Int.cast_add, Int.cast_natCast] using hd
  obtain ⟨u,hu⟩ := invExists hb (by omega : 0 < m+1) ha
  rw [twistMid χ c h u _ (n := m+1) hmid _ _ hu]
  have hh := part (fun i => (lo d a i).val) (fun i => (hi z y i).val)
    (by simp [lo]) (fun i => (lo d a i).isLt) (fun i => (hi z y i).isLt) u
  have hncast (w : W b (m+1)) :
      (num w : ℤ) = ∑ i, ((w i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ) := by
    unfold num
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [← hncast, ← hncast] at hh
  rw [hh hu]
  have htop : hi z y ⟨m+1-1, by omega⟩ = z := Fin.snoc_last _ _
  have hlow (i : Fin m) : lo d a ⟨i.val+1, by omega⟩ = a i := Fin.cons_succ _ _ _
  simp only [htop, hiRev, hlow, front, ψ, F, G, mass, prod_mul_distrib]
  ac_rfl

lemma num_lt (hb : 0 < b) (a : W b n) : num a < b^n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    obtain ⟨⟨d,w⟩, rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Fin b)).surjective a
    change num (lo d w) < _
    rw [numLo, pow_succ']
    have h := Nat.mul_le_mul_left b (show num w + 1 ≤ b^n from ih w)
    rw [Nat.mul_add, mul_one] at h
    omega

lemma digit (a : W b n) (i : Fin n) : (num a / b ^ i.val) % b = (a i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨⟨d,w⟩, rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Fin b)).surjective a
    change num (lo d w) / b ^ i.val % b = (lo d w i).val
    rw [numLo]
    cases i using Fin.cases with
    | zero => simp [lo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    | succ i =>
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _
        (Nat.zero_lt_of_lt d.isLt : 0 < b), Nat.div_eq_of_lt d.isLt, zero_add, ih]
      simp [lo]

lemma sumW {R : Type} [AddCommMonoid R] (hb : 0 < b) (f : ℕ → R) :
    (∑ x ∈ range (b^n), f x) = ∑ a : W b n, f (num a) := by
  let F : W b n → Fin (b^n) := fun a => ⟨num a, num_lt hb a⟩
  have hinj : Function.Injective F := by
    intro a c h
    have h' : num a = num c := congrArg Fin.val h
    exact funext fun i => Fin.ext (by rw [← digit a i, ← digit c i, h'])
  have hcard : Fintype.card (W b n) = Fintype.card (Fin (b^n)) := by
    simp [W, Fintype.card_fun]
  let e := Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hinj,hcard⟩)
  rw [← Fin.sum_univ_eq_sum_range, ← e.sum_comp]
  rfl

def coef (P : Fin b → ℝ) (B : Fin b → ℂ) (w : W b n) : ℂ :=
  ∏ i, (P (w i) : ℂ) * B (w i)

lemma massSum (P : Fin b → ℝ) (h : ∑ d, P d = 1) (n : ℕ) :
    ∑ w : W b n, mass P w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin b) (fun _ => P)]
  simp [h]

lemma coefNorm {P : Fin b → ℝ} (hP : ∀ d, 0 ≤ P d) {B : Fin b → ℂ}
    (hB : ∀ d, ‖B d‖ = 1) (w : W b n) : ‖coef P B w‖ = mass P w := by
  simp only [mass, coef, norm_prod, norm_mul, hB, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hP _)]

lemma appCoef (P : Fin b → ℝ) (B : Fin b → ℂ) (a : W b m) (u : W b n) :
    coef P B (Fin.append a u) = coef P B a * coef P B u := by
  unfold coef
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma hiCoef (P : Fin b → ℝ) (B : Fin b → ℂ) (z : Fin b) (y : W b m) :
    coef P B (hi z y) = coef P B y * (P z * B z) := by
  unfold coef hi
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact congrArg (· * ((P z : ℂ) * B z))
    (Equiv.prod_comp Fin.revPerm (fun i => (P (y i) : ℂ) * B (y i)))

lemma splitSum (f : W b (m + n + (m+1)) → ℂ) :
    (∑ w, f w) = ∑ u : W b n, ∑ z : Fin b, ∑ a : W b m, ∑ y : W b m,
      f (Fin.append (Fin.append a u) (hi z y)) := by
  rw [← (Fin.appendEquiv (α := Fin b) (m+n) (m+1)).sum_comp f, Fintype.sum_prod_type,
    ← (Fin.appendEquiv (α := Fin b) m n).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (f := fun (z : Fin b) (a : W b m) =>
    ∑ y : W b m, f (Fin.append (Fin.append a u) (hi z y)))]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.snocEquiv (n := m) (fun _ => Fin b)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  symm
  exact Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin b))) _ _ (fun _ => rfl)

lemma numSplit (d : Fin b) (a : W b m) (u : W b n) (y : W b (m+1)) :
    num (lo d (Fin.append (Fin.append a u) y)) =
      num (lo d a) + b^(m+1) * num u + b^(m+1+n) * num y := by
  rw [numLo, numApp, numApp, numLo, pow_add, pow_succ, pow_add]
  ring

set_option maxHeartbeats 600000 in
lemma whole (hb : 2 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1) (P : Fin b → ℝ)
    (hP : ∀ d, 0 ≤ P d) (h1 : ∑ d, P d = 1) (r : ℝ) (hr : 0 ≤ r) (hg : Good P r)
    (χ : DirichletCharacter ℂ (b^k)) (hp : χ.IsPrimitive) (h : ℤ) (d : Fin b)
    (hd : IsUnit (((d.val : ℤ) + h : ℤ) : ZMod b))
    (B : Fin b → ℂ) (hB : ∀ z, ‖B z‖ = 1) (l : ℕ) (hl : k = l+1) :
    ‖∑ w : W b l, coef P B w * twist χ h (num (lo d w))‖ ≤ r ^ m := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, l = m + n + (m+1) := ⟨l - (m+m+1), by omega⟩
  subst l
  rw [splitSum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u : W b n, ∑ z : Fin b, mass P u * P z * r^m := by
      refine sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun z _ => ?_
      let H : ℤ := h + (b^(m+1) * num u : ℕ)
      have hd' : IsUnit (((d.val : ℤ) + H : ℤ) : ZMod b) := by
        unfold H
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow,
          ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m), zero_mul, add_zero]
        simpa only [Int.cast_add, Int.cast_natCast] using hd
      let f := fun w : W b m => ∏ i, B (w i)
      have hf (w : W b m) : ‖f w‖ ≤ 1 := by simp [f,norm_prod,hB]
      have hpair := paired hb hk hm P hP h1 r hr hg χ hp H d z hd' f f hf hf
      let c := coef P B u * ((P z : ℂ) * B z)
      have hcn : ‖c‖ = mass P u * P z := by
        rw [show c = _ from rfl, norm_mul, coefNorm hP hB, norm_mul, hB, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hP _)]
      rw [← hcn]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpair (norm_nonneg c))
      rw [← norm_mul]
      apply congrArg norm
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [appCoef, appCoef, hiCoef, numSplit, show k-(m+1) = m+1+n by omega]
      have he (A Y : ℕ) : twist χ h (A + b^(m+1) * num u + Y) = twist χ H (A + Y) := by
        unfold twist H
        rw [show ((A + b^(m+1) * num u + Y : ℕ) : ℤ) + h =
          ((A + Y : ℕ) : ℤ) + (h + (b^(m+1) * num u : ℕ)) by push_cast; ring]
      rw [he]
      simp only [f,c,coef,mass,prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod]
      ac_rfl
    _ = _ := by
      simp only [← sum_mul, ← mul_sum, h1, mul_one, one_mul, massSum P h1]

lemma powerSaving (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ k m : ℕ, 4 ≤ k → k / 2 = m + 1 →
      r ^ m ≤ ((b^k : ℕ) : ℝ) ^ (-η) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlog := Real.log_pos hb'
  have hneg := Real.log_neg hr hr1
  refine ⟨-Real.log r / (5 * Real.log b), div_pos (neg_pos.mpr hneg) (by positivity), fun k m hk hm => ?_⟩
  have hkm : (k : ℝ) ≤ 5 * m := by exact_mod_cast (by omega : k ≤ 5 * m)
  rw [Nat.cast_pow, Real.rpow_def_of_pos (by positivity), Real.log_pow,
    ← Real.exp_log (pow_pos hr m), Real.log_pow, Real.exp_le_exp]
  calc
    _ ≤ Real.log r * k / 5 := by nlinarith
    _ = _ := by field_simp

lemma select {R : Type} [AddCommMonoid R] (d : Fin b) (f : ℕ → R) :
    (∑ x ∈ range (b^(n+1)), if x % b = d.val then f x else 0) =
    ∑ w : W b n, f (num (lo d w)) := by
  rw [sumW (Nat.zero_lt_of_lt d.isLt), DigitBound.words]
  rw [sum_eq_single_of_mem d (mem_univ _)]
  · refine sum_congr rfl fun a _ => ?_
    change (if num (lo d a) % b = d.val then f (num (lo d a)) else 0) = _
    rw [numLo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt, if_pos rfl]
  · intro e _ he
    refine sum_eq_zero fun a _ => ?_
    change (if num (lo e a) % b = d.val then f (num (lo e a)) else 0) = _
    rw [numLo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt, if_neg (mt Fin.ext he)]

def alphabet (A : Finset (Fin b)) (d : Fin b) (n : ℕ) :=
  (range (b^(n+1))).filter (fun x => x % b = d.val ∧ ∀ j : Fin n,
    (⟨(x / b^(j.val+1)) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt d.isLt)⟩ : Fin b) ∈ A)

lemma sparseSum (A : Finset (Fin b)) (d : Fin b) (n : ℕ) (s : ℝ) (f : ℕ → ℂ) :
    (s : ℂ)^n * ∑ x ∈ alphabet A d n, f x =
    ∑ w : W b n, coef (fun z => if z ∈ A then s else 0) (fun _ => 1) w *
      f (num (lo d w)) := by
  unfold alphabet
  rw [sum_filter]
  simp only [ite_and]
  rw [select d, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hd (j : Fin n) :
      (⟨(num (lo d w) / b^(j.val+1)) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt d.isLt)⟩ : Fin b) = w j := by
    apply Fin.ext
    exact (digit (lo d w) j.succ).trans (by rw [lo,Fin.cons_succ])
  simp only [hd,coef,mul_one, apply_ite Complex.ofReal, Complex.ofReal_zero,prod_ite_zero,
    mem_univ, forall_const, prod_const,card_univ,Fintype.card_fin]
  split <;> simp_all

lemma sparseCard (A : Finset (Fin b)) (d : Fin b) (n : ℕ) (s : ℝ)
    (h1 : (∑ z : Fin b, if z ∈ A then s else 0) = 1) :
    s^n * (alphabet A d n).card = (1 : ℝ) := by
  have h := sparseSum A d n s (fun _ => 1)
  have hm := massSum _ h1 n
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_one]
  simp only [sum_const,nsmul_eq_mul,mul_one,coef] at h
  rw [h, ← Complex.ofReal_one, ← hm, Complex.ofReal_sum]
  simp only [mass, Complex.ofReal_prod]
end DigitsV
end
open DigitsV
theorem Conjectures.Goldbach.VdpMissingDigitAndSparseCor : (∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b), d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) := by
  intro b hb A d e hd he hde
  have hb' : 2 ≤ b := by omega
  have hA : 0 < A.card := card_pos.mpr ⟨d,hd⟩
  let s := (A.card : ℝ)⁻¹
  have hs : 0 < s := by unfold s; positivity
  let P := fun z : Fin b => if z ∈ A then s else 0
  have hP (z) : 0 ≤ P z := by unfold P; split <;> positivity
  have h1 : ∑ z, P z = 1 := by
    unfold P s
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  obtain ⟨r,hr,hr1,hh⟩ := contraction hb' s hs
  have hg := hh P hP h1 d e (by simp [P,hd]) (by simp [P,he]) hde
  obtain ⟨η,hη,hpow⟩ := powerSaving hb' hr hr1
  refine ⟨1,η,one_pos,hη,?_⟩
  rintro (_|n) hk h a ha χ hp
  · omega
  let m := (n+1)/2 - 1
  have hm : (n+1)/2 = m+1 := by unfold m; omega
  have h0 := whole hb' hk hm P hP h1 r hr.le hg χ hp h a (unit.mpr ha)
    (fun _ => 1) (by simp) n rfl
  unfold P at h0
  rw [← sparseSum A a n s (twist χ h), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le] at h0
  change ‖∑ x ∈ alphabet A a n, twist χ h x‖ ≤
    1 * ((b^(n+1) : ℕ) : ℝ) ^ (-η) * ((alphabet A a n).card : ℝ)
  apply le_of_mul_le_mul_left _ (pow_pos hs n)
  rw [one_mul, mul_left_comm, sparseCard A a n s h1, mul_one]
  exact h0.trans (hpow _ _ hk hm)
