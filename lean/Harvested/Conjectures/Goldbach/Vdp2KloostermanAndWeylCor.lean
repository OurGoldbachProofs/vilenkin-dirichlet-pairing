import Mathlib
import Conjectures.Goldbach.VdpPairingStepContraction
import Conjectures.Goldbach.VdpDigitPairingMaster

section

namespace Shifted
open Finset
abbrev Word (b n : ℕ) := Fin n → Fin b
variable {b n m : ℕ}

def val (a : Word b n) : ℕ := ∑ i, (a i).val * b ^ i.val
def mass (a : Word b n) : ℕ := ∑ i, (a i).val
def rev (a : Word b n) : Word b n := fun i => a i.rev

theorem val_cons (d : Fin b) (a : Word b n) :
    val (Fin.cons d a : Word b (n + 1)) = d.val + b * val a := by
  rw [val, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, val, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.cons_succ, Fin.val_succ, pow_succ]
  ring

theorem mass_cons (d : Fin b) (a : Word b n) :
    mass (Fin.cons d a : Word b (n + 1)) = d.val + mass a := by
  simp only [mass, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem val_append (a : Word b n) (u : Word b m) :
    val (Fin.append a u) = val a + b ^ n * val u := by
  unfold val
  rw [Fin.sum_univ_add, mul_sum]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem mass_append (a : Word b n) (u : Word b m) :
    mass (Fin.append a u) = mass a + mass u := by
  unfold mass
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem mass_rev (a : Word b n) : mass (rev a) = mass a :=
  Equiv.sum_comp Fin.revPerm (fun i => (a i).val)

theorem mass_le (a : Word b n) : mass a ≤ n * b := by
  calc
    _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ => (a i).isLt.le
    _ = _ := by simp

theorem val_lt (a : Word b n) : val a < b ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have h := ih (Fin.tail a)
    have h₀ := (a 0).isLt
    rw [← Fin.cons_self_tail a, val_cons, pow_succ']
    have he := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at he
    omega

theorem get_val (a : Word b n) (i : Fin n) : val a / b ^ i.val % b = (a i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hb : 0 < b := Nat.zero_lt_of_lt (a 0).isLt
    rw [← Fin.cons_self_tail a, val_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (a 0).isLt]
    · rw [Fin.cons_succ, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (a 0).isLt, zero_add]
      exact ih _ j

theorem val_inj : Function.Injective (val (b := b) (n := n)) := by
  intro a u h
  funext i
  exact Fin.ext ((get_val a i).symm.trans (h ▸ get_val u i))

variable {M : Type} [AddCommMonoid M]

theorem sum_val (b n : ℕ) (f : ℕ → M) :
    ∑ x ∈ range (b^n), f x = ∑ a : Word b n, f (val a) := by
  let g : Word b n → Fin (b^n) := fun a => ⟨val a, val_lt a⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => val_inj (congrArg Fin.val h), ?_⟩
    simp [Word]
  rw [sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective g hg) (fun i => f i.val)).symm

theorem sum_cons (f : Word b (n+1) → M) :
    ∑ d, f d = ∑ z : Fin b, ∑ a : Word b n, f (Fin.cons z a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)) f, Fintype.sum_prod_type]
  rfl

theorem sum_append (f : Word b (n+m) → M) :
    ∑ d, f d = ∑ a : Word b n, ∑ u : Word b m, f (Fin.append a u) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv n m) f, Fintype.sum_prod_type]
  rfl

theorem sum_rev (f : Word b n → M) : ∑ a, f a = ∑ a, f (rev a) :=
  (Equiv.sum_comp (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin b))) f).symm

def words (A : Finset (Fin b)) (p : ℕ) : Finset (Word b p) :=
  univ.filter (fun a : Word b p => ∀ i, a i ∈ A)

theorem words_card (A : Finset (Fin b)) (p : ℕ) :
    (words A p).card = A.card ^ p := by
  have h : words A p = Fintype.piFinset (fun _ : Fin p => A) := by
    ext a
    simp [words,Fintype.mem_piFinset]
  rw [h,Fintype.card_piFinset_const]


def Laws (b k L r ν : ℕ) (F Ψ : ℕ → ℤ) (v : ℤ) : Prop :=
  (¬ (b:ℤ) ∣ v) ∧
  (∀ x y : ℕ, x % b^L = r → ((b^k:ℕ):ℤ) ∣ F (x+b^(k-k/2)*y) - F x -
    ((b^(k-k/2):ℕ):ℤ)*Ψ x*y) ∧
  (∀ s : ℕ, L ≤ s → s+ν+1 ≤ k → ∀ x y : ℕ, x % b^L = r →
    ((b^(s+ν+1):ℕ):ℤ) ∣ Ψ (x+b^s*y) - Ψ x - ((b^(s+ν):ℕ):ℤ)*v*y)

noncomputable def oscillation (b k : ℕ) (F : ℕ → ℤ) (α : ℝ) (x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((α : ℂ) * (x : ℂ) + ((F x : ℂ) / ((b^k:ℕ):ℂ))))

noncomputable def tailSum (A : Finset (Fin b)) (k L r : ℕ) (F : ℕ → ℤ) (α : ℝ) :=
  ∑ w ∈ words A (k-L), oscillation b k F α (r + b^L * val w)

theorem val_take (a : Word b n) (s : ℕ) (hs : s ≤ n) :
    ∃ q : ℕ, val a = val (fun j : Fin s => a ⟨j.val, by omega⟩) + b^s*q := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
  refine ⟨val (fun j : Fin r => a (Fin.natAdd s j)),?_⟩
  unfold val
  rw [Fin.sum_univ_add,mul_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  simp only [Fin.val_natAdd, pow_add]
  ring

theorem val_step (a : Word b n) (i : Fin n) :
    ∃ q : ℕ, val a = val (fun j : Fin i.val => a ⟨j.val, by omega⟩) +
        b^i.val*((a i).val + b*q) := by
  obtain ⟨q,hq⟩ := val_take a (i.val+1) i.isLt
  refine ⟨q,?_⟩
  rw [hq,pow_succ]
  unfold val
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, Fin.eta]
  ring

end Shifted

end

section

noncomputable section
namespace Shifted
open Finset Conjectures.Goldbach

variable {b : ℕ}

def uniform (A : Finset (Fin b)) (d : Fin b) : ℝ :=
  if d ∈ A then (A.card:ℝ)⁻¹ else 0

theorem uniform_nonneg (A : Finset (Fin b)) (d : Fin b) : 0 ≤ uniform A d := by
  unfold uniform
  split <;> positivity

theorem uniform_sum {A : Finset (Fin b)} (hA : A.Nonempty) :
    ∑ d, uniform A d = 1 := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  unfold uniform
  rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']

theorem gap (hb : 3 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℤ, (¬(b:ℤ) ∣ c) →
      δ ≤ ‖(1:ℂ) - Complex.exp (2*(Real.pi:ℂ)*Complex.I*((c:ℂ)/b))‖^2 := by
  let : NeZero b := ⟨by omega⟩
  let : Fact (1 < b) := ⟨by omega⟩
  let f (z : ZMod b) := ‖(1:ℂ) - ZMod.stdAddChar z‖^2
  obtain ⟨z,hz,hmin⟩ := exists_min_image (univ.erase (0 : ZMod b)) f
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  have hne : 1 - ZMod.stdAddChar z ≠ 0 := by
    intro h
    apply (mem_erase.mp hz).1
    apply ZMod.injective_stdAddChar
    exact (sub_eq_zero.mp h).symm.trans (AddChar.map_zero_eq_one _).symm
  refine ⟨f z,pow_pos (norm_pos_iff.mpr hne) 2,?_⟩
  intro c hc
  have hu : (c : ZMod b) ≠ 0 := fun he => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have h := hmin c (mem_erase.mpr ⟨hu,mem_univ _⟩)
  simpa only [f,ZMod.stdAddChar_coe,mul_div_assoc] using h

theorem single (hb : 3 ≤ b) (A : Finset (Fin b)) (d₁ d₂ : Fin b)
    (h₁ : d₁ ∈ A) (h₂ : d₂ ∈ A)
    (hd : Nat.Coprime ((d₁.1:ℤ) - (d₂.1:ℤ)).natAbs b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ v : ℤ, (¬ (b:ℤ) ∣ v) →
    ∀ x : Fin b → ℂ,
      (∑ z : Fin b, ‖∑ d : Fin b, (Real.sqrt (uniform A d * uniform A z) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ))) * x d‖ ^ 2)
          ≤ ρ ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2 := by
  have hA : A.Nonempty := ⟨d₁,h₁⟩
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  obtain ⟨δ,hδ,hgap⟩ := gap hb
  let p := (A.card:ℝ)⁻¹
  have hp : 0 < p := by unfold p; positivity
  let u := max (1/2:ℝ) (1-p*p*p*p*δ)
  have hu : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  refine ⟨Real.sqrt u,Real.sqrt_pos_of_pos hu,(Real.sqrt_lt hu.le zero_le_one).mpr ?_,?_⟩
  · rw [one_pow]
    exact max_lt (by norm_num) (sub_lt_self _ (by positivity))
  intro v hv x
  have h := (VdpPairingStepContraction b (by omega) (uniform A) (uniform A) v
    (uniform_nonneg A) (uniform_nonneg A) (uniform_sum hA) (uniform_sum hA)).2 d₁ d₂ d₁ d₂ x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Real.sq_sqrt hu.le]
  refine le_trans ?_ (le_max_right _ _)
  simp only [uniform,ite_eq_left h₁,ite_eq_left h₂]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (hgap _ ?_) (by positivity)) _
  intro hbad
  have hu : IsUnit (((d₁.val:ℤ) - d₂.val : ℤ) : ZMod b) := by
    cases e : ((d₁.val:ℤ) - d₂.val : ℤ) with
    | ofNat n =>
      rw [e] at hd
      simpa using (ZMod.isUnit_iff_coprime _ _).mpr hd
    | negSucc n =>
      rw [e,Int.negSucc_eq,Int.natAbs_neg] at hd
      rw [Int.negSucc_eq, Int.cast_neg, IsUnit.neg_iff]
      simpa using (ZMod.isUnit_iff_coprime (n+1) b).mpr hd
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbad
  rw [Int.cast_mul,Int.cast_mul] at hzero
  apply hv
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  apply hu.mul_right_cancel
  rw [zero_mul]
  apply hu.mul_right_cancel
  rw [zero_mul]
  exact hzero

variable {m : ℕ}

theorem strip (A : Finset (Fin b)) (hA : A.Nonempty)
    (H : (Fin m → Fin b) → (Fin m → Fin b) → ℂ) :
    (∑ a ∈ univ.filter (fun a : Fin m → Fin b => ∀ i, a i ∈ A),
      ∑ y ∈ univ.filter (fun y : Fin m → Fin b => ∀ i, y i ∈ A), H a y) =
      ((A.card:ℂ)^(2*m)) * (∑ a, ∑ y, ((∏ i, uniform A (a i) * uniform A (y i) : ℝ) : ℂ) * H a y) := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  have h0 (a : Fin m → Fin b) (ha : ¬∀ i, a i ∈ A) :
      (∏ i, uniform A (a i)) = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp ha
    exact prod_eq_zero (mem_univ i) (by simp [uniform,hi])
  have h1 (a : Fin m → Fin b) (ha : ∀ i, a i ∈ A) :
      (∏ i, uniform A (a i)) = ((A.card:ℝ)⁻¹)^m := by
    simp [uniform,ha]
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ i, a i ∈ A
  · rw [ite_eq_left ha,sum_filter,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ i, y i ∈ A
    · rw [ite_eq_left hy,prod_mul_distrib,h1 a ha,h1 y hy,← mul_assoc]
      have he : (A.card:ℂ)^(2*m) * (((((A.card:ℝ)⁻¹)^m * ((A.card:ℝ)⁻¹)^m : ℝ)) : ℂ) = 1 := by
        have hc' : (A.card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        rw [two_mul,← pow_add,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,
          inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc')]
      rw [he,one_mul]
    · simp only [ite_eq_right hy,prod_mul_distrib,h0 y hy,mul_zero,Complex.ofReal_zero,zero_mul]
  · simp only [ite_eq_right ha,prod_mul_distrib,h0 a ha,zero_mul,Complex.ofReal_zero,
      sum_const_zero,mul_zero]

def Works (A : Finset (Fin b)) (ρ : ℝ) : Prop :=
  ∀ m : ℕ,
    ∀ v : ℤ, (¬ (b:ℤ) ∣ v) →
    ∀ (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
      (fIn fOut : (Fin m → Fin b) → ℂ),
    (∀ i pre z, ‖φ i pre z‖ ≤ 1) → (∀ a, ‖fIn a‖ ≤ 1) → (∀ y, ‖fOut y‖ ≤ 1) →
    ‖∑ a ∈ univ.filter (fun a : Fin m → Fin b => ∀ i, a i ∈ A),
      ∑ y ∈ univ.filter (fun y : Fin m → Fin b => ∀ i, y i ∈ A),
      fIn a * fOut y * ∏ i : Fin m, (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ) / (b : ℂ))))‖ ≤
        (A.card:ℝ)^(2*m) * ρ^m

theorem contract (hb : 3 ≤ b) (A : Finset (Fin b)) (d₁ d₂ : Fin b)
    (h₁ : d₁ ∈ A) (h₂ : d₂ ∈ A)
    (hd : Nat.Coprime ((d₁.1:ℤ) - (d₂.1:ℤ)).natAbs b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ Works A ρ := by
  obtain ⟨ρ,hρ,hρ',hop⟩ := single hb A d₁ d₂ h₁ h₂ hd
  refine ⟨ρ,hρ,hρ',?_⟩
  intro m v hv φ fIn fOut hφ hi ho
  have hA : A.Nonempty := ⟨d₁,h₁⟩
  have h := VdpDigitPairingMaster b m (by omega) (fun _ => uniform A) (fun _ => uniform A)
    (fun _ => ρ) v (fun _ => uniform_nonneg A) (fun _ => uniform_nonneg A)
    (fun _ => uniform_sum hA) (fun _ => uniform_sum hA) (fun _ => hρ.le)
    (fun _ => hop v hv) φ fIn fOut hφ hi ho
  rw [strip A hA,norm_mul,norm_pow,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [prod_const,card_univ,Fintype.card_fin,mul_assoc] using h

end Shifted

end
end

section

namespace Shifted
open Finset
noncomputable section
variable {b k L r ν m : ℕ} {F Ψ : ℕ → ℤ} {v : ℤ}

def phase (u y : ℤ) (q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u * y : ℤ) : ℂ) / (q : ℂ)))

theorem phase_norm (u y : ℤ) (q : ℕ) : ‖phase u y q‖ = 1 := by
  have e := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((u*y : ℤ) / (q : ℝ)))
  unfold phase
  convert e using 3
  push_cast
  ring

theorem phase_scale (u y : ℤ) (b n i j : ℕ) (hb : 0 < b) (he : n = i+j) :
    phase u (y * ((b ^ i : ℕ) : ℤ)) (b ^ n) = phase u y (b ^ j) := by
  rw [he, pow_add, phase, phase]
  push_cast
  have : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  congr 1
  field_simp

theorem phase_correct (u v r y : ℤ) (b k t : ℕ) (hb : 0 < b)
    (he : ((b^(k+1) : ℕ):ℤ) ∣ (u-r-((b^k : ℕ):ℤ)*v*t)) :
    phase u y (b ^ (k+1)) =
      phase r y (b ^ (k+1)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * t * y : ℤ) : ℂ) / (b : ℂ))) := by
  obtain ⟨w, hw⟩ := he
  have hu : u = r + ((b^k : ℕ):ℤ)*v*t + ((b^(k+1) : ℕ):ℤ)*w := by linarith
  rw [phase, phase, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨w*y, ?_⟩
  rw [hu]
  push_cast
  have : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [pow_succ]
  field_simp

def lin (α : ℝ) (x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((α:ℂ) * (x:ℂ)))

theorem lin_norm (α : ℝ) (x : ℕ) : ‖lin α x‖ = 1 := by
  unfold lin
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * α * x) using 3
  push_cast
  ring

theorem osc_norm (b k : ℕ) (F : ℕ → ℤ) (α : ℝ) (x : ℕ) :
    ‖oscillation b k F α x‖ = 1 := by
  unfold oscillation
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (α*x + (F x:ℝ)/(b^k:ℕ))) using 3
  push_cast
  ring

theorem osc_split (hb : 0 < b) (h : Laws b k L r ν F Ψ v)
    (α : ℝ) (x y : ℕ) (hx : x % b^L = r) :
    oscillation b k F α (x + b^(k-k/2)*y) =
      oscillation b k F α x * lin α (b^(k-k/2)*y) * phase (Ψ x) y (b^(k/2)) := by
  obtain ⟨w,hw⟩ := h.2.1 x y hx
  have he : F (x + b^(k-k/2)*y) =
      F x + ((b^(k-k/2):ℕ):ℤ)*Ψ x*y + ((b^k:ℕ):ℤ)*w := by linarith
  unfold oscillation lin phase
  rw [← Complex.exp_add,← Complex.exp_add,Complex.exp_eq_exp_iff_exists_int,he]
  refine ⟨w, ?_⟩
  have hnb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  have hpow : (b:ℂ)^k = (b:ℂ)^(k-k/2)*(b:ℂ)^(k/2) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp
  <;> ring

def baseNum (L r U : ℕ) (a : Word b m) : ℕ := r + b^L * (val a + b^m * U)

theorem base_mod (hr : r < b^L) (U : ℕ) (a : Word b m) :
    baseNum L r U a % b^L = r := by
  rw [baseNum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem step_val (hr : r < b^L) (h : Laws b k L r ν F Ψ v) (hm : k/2 = L+ν+m)
    (U : ℕ) (a : Word b m) (i : Fin m) :
    ((b^(L+i.val+ν+1):ℕ):ℤ) ∣ Ψ (baseNum L r U a) -
      Ψ (r + b^L*val (fun j : Fin i.val => a ⟨j.val,by omega⟩)) -
      ((b^(L+i.val+ν):ℕ):ℤ) * v * (a i).val := by
  obtain ⟨q,hq⟩ := val_step a i
  let w := q + b^(m-(i.val+1))*U
  let x := r+b^L*val (fun j : Fin i.val => a ⟨j.val,by omega⟩)
  have hx : x % b^L = r := by unfold x; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have he : baseNum L r U a = x + b^(L+i.val)*((a i).val+b*w) := by
    have eq : b^m = b^i.val * b * b^(m-(i.val+1)) := by
      rw [← pow_succ, ← pow_add, Nat.add_sub_of_le (by omega)]
    unfold baseNum x w
    rw [hq,eq,pow_add]
    ring
  obtain ⟨s,hs⟩ := h.2.2 (L+i.val) (by omega) (by omega) x ((a i).val+b*w) hx
  refine ⟨s + v*w, ?_⟩
  rw [he, pow_succ,Nat.cast_mul]
  rw [pow_succ,Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at hs
  change Ψ _ - Ψ x - _ = _
  linear_combination hs

def localPhase (L r ν : ℕ) (Ψ : ℕ → ℤ) (i : Fin m) (a : Word b i.val) (z : Fin b) :=
  phase (Ψ (r+b^L * val a)) z.val (b^(L+i.val+ν+1))

theorem paired (hb : 0 < b) (hr : r < b^L) (h : Laws b k L r ν F Ψ v)
    (hm : k/2 = L+ν+m) (U : ℕ) (a y : Word b m) :
    phase (Ψ (baseNum L r U a)) (val (rev y)) (b^(k/2)) =
      ∏ i : Fin m, (localPhase L r ν Ψ i (fun t => a ⟨t.1,Nat.lt_trans t.2 i.2⟩) (y i) *
        Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
          (((v * ((a i).val:ℤ) * ((y i).val:ℤ) : ℤ) : ℂ) / (b:ℂ)))) := by
  let W := Ψ (baseNum L r U a)
  have hs : phase W (val (rev y)) (b^(k/2)) =
      ∏ i : Fin m, phase W (((rev y i).val:ℤ) * ((b^i.val:ℕ):ℤ)) (b^(k/2)) := by
    unfold val phase
    rw [Nat.cast_sum]
    simp only [Nat.cast_mul, Finset.mul_sum, Int.cast_sum, Finset.sum_div, Complex.exp_sum]
  rw [hs, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ => ?_
  change phase W (((rev y i.rev).val:ℤ) * ((b^i.rev.val:ℕ):ℤ)) (b^(k/2)) = _
  rw [rev,Fin.rev_rev,phase_scale _ _ _ _ _ (L+i.val+ν+1) hb (by rw [Fin.val_rev]; omega)]
  exact phase_correct _ _ _ _ _ _ _ hb (step_val hr h hm U a i)

end
end Shifted

end

section

namespace Shifted
open Finset
noncomputable section
variable {b k m l h L r ν : ℕ} {F Ψ : ℕ → ℤ} {v : ℤ}
variable {M : Type} [AddCommMonoid M]

theorem sum_join (A : Finset (Fin b)) (f : Word b (m+l) → M) :
    ∑ w ∈ words A (m+l), f w =
      ∑ a ∈ words A m, ∑ u ∈ words A l, f (Fin.append a u) := by
  have e (a : Word b m) (u : Word b l) :
      (∀ j, Fin.append a u j ∈ A) ↔ (∀ i, a i ∈ A) ∧ ∀ i, u i ∈ A := by
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd l i), fun i => by simpa using h (Fin.natAdd m i)⟩
    · rintro ⟨ha,hu⟩ j
      exact Fin.addCases (motive := fun j => Fin.append a u j ∈ A)
        (fun i => by simpa using ha i) (fun i => by simpa using hu i) j
  simp only [words, sum_filter]
  rw [sum_append]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ i, a i ∈ A <;> simp [e,ha]

theorem sum_reverse (A : Finset (Fin b)) (f : Word b m → M) :
    ∑ w ∈ words A m, f w = ∑ y ∈ words A m, f (rev y) := by
  rw [words, sum_filter, sum_filter, sum_rev]
  refine sum_congr rfl fun a _ => ?_
  have h : (∀ i, rev a i ∈ A) ↔ ∀ i, a i ∈ A :=
    ⟨fun he i => by simpa [rev] using he i.rev,fun he i => he i.rev⟩
  simp only [h]

def mixed (u : Word b l) (z : Word b h) (a y : Word b m) :=
  Fin.append a (Fin.append u (Fin.append (rev y) z))

theorem sum_mixed (A : Finset (Fin b)) (f : Word b (m+(l+(m+h))) → M) :
    ∑ w ∈ words A (m+(l+(m+h))), f w =
    ∑ u ∈ words A l, ∑ z ∈ words A h, ∑ a ∈ words A m, ∑ y ∈ words A m,
      f (mixed u z a y) := by
  simp_rw [sum_join]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := words A h)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  exact sum_reverse A (fun y => f (Fin.append a (Fin.append u (Fin.append y z))))

def lump (m : ℕ) (u : Word b l) (z : Word b h) := val u + b^(l+m)*val z

theorem val_mixed (U : Word b l) (z : Word b h) (a y : Word b m) (r : ℕ)
    (ht : k-k/2 = L+m+l) :
    r + b^L * val (mixed U z a y) =
      baseNum L r (lump m U z) a + b^(k-k/2)*val (rev y) := by
  simp only [mixed, val_append, baseNum, lump, ht, pow_add]
  ring

theorem paired_bound (A : Finset (Fin b)) (hb : 3 ≤ b) {ρ : ℝ} (hc : Works A ρ)
    (hr : r < b^L) (hs : Laws b k L r ν F Ψ v) (hm : k/2 = L+ν+m)
    (ht : k-k/2 = L+m+l) (α : ℝ) (u : Word b l) (z : Word b h) :
    ‖∑ a ∈ words A m, ∑ y ∈ words A m,
      oscillation b k F α (r + b^L * val (mixed u z a y))‖ ≤ (A.card : ℝ)^(2*m) * ρ^m := by
  let B := lump m u z
  let fIn (a : Word b m) := oscillation b k F α (baseNum L r B a)
  let fOut (y : Word b m) := lin α (b^(k-k/2)*val (rev y))
  have hpair := hc m v hs.1 (localPhase L r ν Ψ) fIn fOut
    (fun i a d => (phase_norm _ _ _).le) (fun a => (osc_norm _ _ _ _ _).le)
    (fun y => (lin_norm _ _).le)
  refine le_trans (le_of_eq ?_) hpair
  apply congrArg norm
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [val_mixed u z a y r ht,osc_split (by omega) hs _ _ _ (base_mod hr _ a),
    paired (by omega) hr hs hm]

theorem tail_bound (A : Finset (Fin b)) (hb : 3 ≤ b) {ρ : ℝ} (hc : Works A ρ)
    (hr : r < b^L) (hs : Laws b k L r ν F Ψ v) (hm : k/2 = L+ν+m) (α : ℝ) :
    ‖tailSum A k L r F α‖ ≤ (A.card:ℝ)^(k-L) * ρ^m := by
  let l := k-k/2-(L+m)
  have ht : k-k/2 = L+m+l := by omega
  have hlen : k-L = m+(l+(m+(L+ν))) := by omega
  unfold tailSum
  rw [hlen, sum_mixed]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun u _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ =>
    paired_bound A hb hc hr hs hm ht α u z)).trans_eq ?_
  rw [sum_const, sum_const, words_card, words_card, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  simp only [pow_add, two_mul]
  ring

end
end Shifted

end

section

namespace Shifted
open Finset
noncomputable section
variable {b k n L m r : ℕ}
variable {M : Type} [AddCommMonoid M]

def allE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) :=
  (range (b^k)).filter (fun x => ∀ j : Fin k,
    (⟨x / b^j.val % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ∈ A)

def fixedE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) (a0 : Fin b) :=
  (range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1),
    (⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ∈ A)

theorem sum_allE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) (f : ℕ → M) :
    ∑ x ∈ allE hb A k, f x = ∑ a ∈ words A k, f (val a) := by
  rw [allE,sum_filter,sum_val,words,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have h (i : Fin k) :
      (⟨val a / b^i.val % b,Nat.mod_lt _ (by omega)⟩ : Fin b) = a i := Fin.ext (get_val a i)
  simp only [h]

theorem card_allE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) :
    (allE hb A k).card = A.card ^ k := by
  simpa only [sum_const,smul_eq_mul,mul_one,words_card] using sum_allE hb A k (fun _ => (1:ℕ))

theorem sum_fixedE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) (hk : 0 < k)
    (a0 : Fin b) (f : ℕ → M) :
    ∑ x ∈ fixedE hb A k a0, f x =
      ∑ w ∈ words A (k-1), f (a0.val+b^1*val w) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [fixedE,sum_filter,sum_val,sum_cons,words,sum_filter,pow_one]
    have h (d : Fin b) (w : Word b n) (i : Fin n) :
        (⟨val (Fin.cons d w : Word b (n+1)) / b^(i.val+1) % b,
          Nat.mod_lt _ (by omega)⟩ : Fin b) = w i := by
      apply Fin.ext
      simpa only [Fin.val_succ,Fin.cons_succ] using get_val (Fin.cons d w : Word b (n+1)) i.succ
    have h0 (d : Fin b) (w : Word b n) : val (Fin.cons d w : Word b (n+1)) % b = d.val := by
      rw [val_cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d.isLt]
    simp only [Nat.succ_sub_one,h,h0,Fin.val_inj]
    rw [sum_eq_single a0]
    · simp [val_cons]
    · intro d _ hd
      simp [hd]
    · simp

theorem card_fixedE (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) (hk : 0 < k)
    (a0 : Fin b) : (fixedE hb A k a0).card = A.card ^ (k-1) := by
  simpa only [sum_const,smul_eq_mul,mul_one,words_card] using sum_fixedE hb A k hk a0 (fun _ => (1:ℕ))

theorem split_low (A : Finset (Fin b)) (f : ℕ → M) {n L : ℕ} (hn : L ≤ n) :
    (∑ a ∈ words A n, f (val a)) =
      ∑ d ∈ words A L, ∑ v ∈ words A (n-L), f (val d + b^L * val v) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left,sum_join]
  exact sum_congr rfl fun d _ => sum_congr rfl fun v _ => by rw [val_append]

theorem split_allE (hb : 3 ≤ b) (A : Finset (Fin b)) {k L : ℕ} (hL : L ≤ k)
    (F : ℕ → ℤ) (α : ℝ) :
    ∑ x ∈ allE hb A k, oscillation b k F α x =
      ∑ d ∈ words A L, tailSum A k L (val d) F α := by
  rw [sum_allE, split_low A _ hL]
  rfl

theorem plain (A : Finset (Fin b)) (k L r : ℕ) (F : ℕ → ℤ) (α : ℝ) :
    ‖tailSum A k L r F α‖ ≤ (A.card:ℝ)^(k-L) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [osc_norm,words_card]

theorem count_bad (A : Finset (Fin b)) (bad : Finset ℕ) {a L : ℕ} (h : a ≤ L) :
    ((words A L).filter (fun d => val d % b^a ∈ bad)).card ≤
      bad.card * A.card ^ (L-a) := by
  have hn := split_low A (fun x => if x % b^a ∈ bad then (1:ℕ) else 0) h
  have he (d : Word b a) (v : Word b (L-a)) : (val d + b^a * val v) % b^a = val d :=
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (val_lt d))
  have hm : ((words A a).filter fun d => val d ∈ bad).card ≤ bad.card :=
    card_le_card_of_injOn val (fun _ hd => (mem_filter.mp hd).2) val_inj.injOn
  calc
    _ = ∑ d ∈ words A L, (if val d % b^a ∈ bad then (1:ℕ) else 0) := by simp [sum_boole]
    _ = ∑ d ∈ (words A a).filter (fun d => val d ∈ bad), A.card ^ (L-a) := by
      rw [hn,sum_filter]
      refine sum_congr rfl fun d _ => ?_
      simp only [he]
      by_cases hd : val d ∈ bad <;> simp [hd,words_card]
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hm

end
end Shifted

end

section

namespace Shifted
open Polynomial Finset

/-- Removing a factor that is nonzero modulo a shorter prime power. -/
theorem remove_power {p x y : ℤ} (hp : Prime p) (a d : ℕ)
    (hx : ¬ p^a ∣ x) (h : p^(a+d) ∣ x*y) : p^d ∣ y := by
  induction a generalizing x with
  | zero => simp at hx
  | succ a ih =>
    by_cases hpx : p ∣ x
    · obtain ⟨u, rfl⟩ := hpx
      rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at hx
      rw [Nat.succ_add, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      exact ih hx h
    · exact hp.pow_dvd_of_dvd_mul_left d hpx ((pow_dvd_pow p (Nat.le_add_left d _)).trans h)

theorem synthetic (q : ℤ[X]) (x : ℤ) :
    (X - C x) * (q /ₘ (X - C x)) = q - C (q.eval x) := by
  rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval]

theorem synthetic_eval (q : ℤ[X]) (x y : ℤ) :
    (y-x) * (q /ₘ (X-C x)).eval y = q.eval y - q.eval x := by
  simpa only [eval_mul, eval_sub, eval_X, eval_C] using
    congrArg (Polynomial.eval y) (synthetic q x)

/-- One high root accounts for a single residue. Each other residue
gives a high root of the quotient with one fewer degree. -/
theorem bad_aux {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a)
    (r : ℕ) (q : ℤ[X]) (hr : q.natDegree ≤ r) (hq : ¬ C (p:ℤ) ∣ q) :
    ∃ bad : Finset ℕ, bad.card ≤ r ∧ ∀ x : ℕ,
      (p:ℤ)^((r+1)*a) ∣ q.eval (x:ℤ) → x % p^a ∈ bad := by
  induction r generalizing q with
  | zero =>
    refine ⟨∅, le_rfl, fun x hx => (hq ?_).elim⟩
    have hd : (p:ℤ) ∣ q.eval (x:ℤ) := (dvd_pow_self _ (by omega : (0+1)*a ≠ 0)).trans hx
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hr)] at hd ⊢
    rw [eval_C] at hd
    exact map_dvd C hd
  | succ r ih =>
    by_cases h : ∃ y : ℕ, (p:ℤ)^((r+1+1)*a) ∣ q.eval (y:ℤ)
    · obtain ⟨y, hy⟩ := h
      let g := q /ₘ (X-C (y:ℤ))
      have hg : g.natDegree ≤ r := by
        rw [show g = q /ₘ (X-C (y:ℤ)) from rfl,
          natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
        omega
      have hcop : ¬ C (p:ℤ) ∣ g := by
        intro hcg
        have hdiv : (p:ℤ) ∣ q.eval (y:ℤ) :=
          (dvd_pow_self _ (Nat.mul_pos (Nat.succ_pos _) ha).ne').trans hy
        have h₁ : C (p:ℤ) ∣ q - C (q.eval (y:ℤ)) := by
          rw [← synthetic]
          exact dvd_mul_of_dvd_right hcg _
        exact hq (by simpa using dvd_add h₁ (map_dvd C hdiv))
      obtain ⟨s, hs, hroot⟩ := ih g hg hcop
      refine ⟨insert (y % p^a) s, (card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
      intro x hx
      rw [mem_insert]
      by_cases he : x % p^a = y % p^a
      · exact Or.inl he
      refine Or.inr (hroot x ?_)
      have hne : ¬ (p:ℤ)^a ∣ ((x:ℤ)-(y:ℤ)) := by
        intro hxy
        apply he
        symm
        apply Nat.modEq_of_dvd
        rwa [Nat.cast_pow]
      apply remove_power (Nat.prime_iff_prime_int.mp hp) a _ hne
      unfold g
      rw [synthetic_eval, show a + (r+1)*a = (r+1+1)*a by ring]
      exact dvd_sub hx hy
    · exact ⟨∅, Nat.zero_le _, fun x hx => (h ⟨x,hx⟩).elim⟩

theorem polynomial_bad (p : ℕ) (hp : Nat.Prime p) (f : Polynomial ℤ)
    (hf : ∃ j : ℕ, 2 ≤ j ∧ ¬ ((p : ℤ) ∣ ((j * (j - 1) : ℕ) : ℤ) * f.coeff j)) :
    ∃ D M : ℕ, 0 < D ∧ ∀ a : ℕ, 0 < a → ∃ bad : Finset ℕ, bad.card ≤ M ∧ ∀ x : ℕ,
      ((p^(D*a):ℕ):ℤ) ∣ ((Polynomial.derivative (Polynomial.derivative f)).eval (x:ℤ)) →
        x % p^a ∈ bad := by
  let q := derivative (derivative f)
  have hq : ¬ C (p:ℤ) ∣ q := by
    obtain ⟨j, hj, h⟩ := hf
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i+1+1 := ⟨j-2, by omega⟩
    intro hd
    have hh := (C_dvd_iff_dvd_coeff _ _).mp hd i
    apply h
    convert hh using 1
    unfold q
    rw [coeff_derivative, coeff_derivative, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨q.natDegree+1, q.natDegree, Nat.succ_pos _, fun a ha => ?_⟩
  simp only [Nat.cast_pow]
  exact bad_aux hp ha q.natDegree q le_rfl hq

end Shifted

end

section

namespace Shifted
open Polynomial

theorem integer_taylor (q : ℤ[X]) (x h : ℤ) :
    h^2 ∣ q.eval (x+h) - q.eval x - h*(derivative q).eval x := by
  let g := q /ₘ (X - C x)
  have hd : g.eval x = (derivative q).eval x := by
    simpa only [g, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero] using congrArg (Polynomial.eval x)
        (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative q x)
  have hg : h ∣ g.eval (x+h) - g.eval x := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub (x+h) x g
  have hs : h * g.eval (x+h) = q.eval (x+h) - q.eval x := by
    simpa only [g, add_sub_cancel_left] using synthetic_eval q x (x+h)
  rw [← hs, ← hd, ← mul_sub, sq]
  exact mul_dvd_mul_left _ hg

theorem natural_taylor (q : ℤ[X]) (p s m x y : ℕ) (hm : m ≤ s+s) :
    ((p^m:ℕ):ℤ) ∣ q.eval ((x+p^s*y : ℕ):ℤ) - q.eval (x:ℤ) -
      ((p^s:ℕ):ℤ)*(derivative q).eval (x:ℤ) * y := by
  rw [Nat.cast_add, Nat.cast_mul, mul_right_comm _ ((derivative q).eval _)]
  refine dvd_trans ?_ (integer_taylor q x (((p^s:ℕ):ℤ)*y))
  rw [mul_pow]
  apply dvd_mul_of_dvd_left
  rw [sq, ← Nat.cast_mul, ← pow_add]
  exact_mod_cast pow_dvd_pow p hm

theorem split_power (p : ℤ) (L : ℕ) (u : ℤ) (h : ¬ p^L ∣ u) :
    ∃ ν : ℕ, ν < L ∧ ∃ v : ℤ, ¬ p ∣ v ∧ u = p^ν * v := by
  induction L generalizing u with
  | zero => simp at h
  | succ L ih =>
    by_cases hd : p ∣ u
    · obtain ⟨w, rfl⟩ := hd
      have hw : ¬ p^L ∣ w := fun he => h (by rw [pow_succ']; exact mul_dvd_mul_left _ he)
      obtain ⟨ν, hν, v, hv, hwv⟩ := ih w hw
      exact ⟨ν+1, by omega, v, hv, by rw [hwv, pow_succ', mul_assoc]⟩
    · exact ⟨0, Nat.succ_pos L, u, hd, by simp⟩

theorem derivative_step (q : ℤ[X]) (p L r ν : ℕ) (v : ℤ) (hν : ν < L)
    (hv : (derivative q).eval (r:ℤ) = (p : ℤ)^ν * v)
    (s : ℕ) (hs : L ≤ s) (x y : ℕ) (hx : x % p^L = r) :
    ((p^(s+ν+1):ℕ):ℤ) ∣ q.eval ((x+p^s*y:ℕ):ℤ) - q.eval (x:ℤ) -
      ((p^(s+ν):ℕ):ℤ)*v*y := by
  have hmod : r ≡ x [MOD p^L] := by rw [← hx]; exact Nat.mod_mod _ _
  have hc : ((p^L:ℕ):ℤ) ∣ (derivative q).eval (x:ℤ) - (derivative q).eval (r:ℤ) :=
    hmod.dvd.trans (sub_dvd_eval_sub _ _ _)
  have ha := natural_taylor q p s (s+ν+1) x y (by omega)
  have hb : ((p^(s+ν+1):ℕ):ℤ) ∣
      ((p^s:ℕ):ℤ)*((derivative q).eval (x:ℤ) - (derivative q).eval (r:ℤ))*y := by
    apply dvd_mul_of_dvd_left
    refine dvd_trans ?_ (mul_dvd_mul_left ((p^s:ℕ):ℤ) hc)
    rw [← Nat.cast_mul, ← pow_add]
    exact_mod_cast pow_dvd_pow p (by omega : s+ν+1 ≤ s+L)
  have h := dvd_add ha hb
  convert h using 1
  rw [hv, pow_add, Nat.cast_mul, Nat.cast_pow p ν]
  ring

theorem polynomial_laws {p : ℕ} (_hp : Nat.Prime p) (f : Polynomial ℤ) (k L r : ℕ)
    (hg : ¬ ((p^L:ℕ):ℤ) ∣ ((Polynomial.derivative (Polynomial.derivative f)).eval (r:ℤ))) :
    ∃ ν : ℕ, ν < L ∧ ∃ (Ψ : ℕ → ℤ) (v : ℤ),
      Laws p k L r ν (fun x => f.eval (x:ℤ)) Ψ v := by
  rw [Nat.cast_pow] at hg
  obtain ⟨ν, hν, v, hv, hval⟩ := split_power _ _ _ hg
  refine ⟨ν, hν, fun x => (derivative f).eval (x:ℤ), v, hv, ?_, ?_⟩
  · intro x y _
    exact natural_taylor f p (k-k/2) k x y (by omega)
  · intro s hs _ x y hx
    exact derivative_step (derivative f) p L r ν v hν hval s hs x y hx

end Shifted

end

section

namespace Shifted

noncomputable def kinv (b k x : ℕ) : ℤ :=
  ((x : ZMod (b^k))⁻¹).val

theorem kinv_prod {b k t x : ℕ} (hb : 0 < b) (hx : Nat.Coprime x b) (ht : t ∣ b^k) :
    (x : ZMod t) * (kinv b k x : ZMod t) = 1 := by
  have : NeZero b := ⟨hb.ne'⟩
  have h : (x : ZMod (b^k)) * (kinv b k x : ZMod (b^k)) = 1 := by
    rw [kinv, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hx.pow_right k))
  have he := congrArg (ZMod.castHom ht (ZMod t)) h
  simpa only [map_mul, map_natCast, map_intCast, map_one] using he

theorem kinv_coprime {b x : ℕ} (a : Fin b) (ha : Nat.Coprime a.val b)
    (hx : x % b = a.val) : Nat.Coprime x b := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [← ZMod.natCast_mod, hx]
  exact (ZMod.isUnit_iff_coprime _ _).mpr ha

theorem kinv_equal {b k x : ℕ} (hb : 0 < b) (hk : 0 < k)
    (a : Fin b) (ha : Nat.Coprime a.val b) (hx : x % b = a.val) :
    (kinv b k x : ZMod b) = (kinv b k a.val : ZMod b) := by
  have hp := kinv_prod hb (kinv_coprime a ha hx) (dvd_pow_self b hk.ne')
  rw [← ZMod.natCast_mod, hx] at hp
  exact ((ZMod.isUnit_iff_coprime _ _).mpr ha).mul_left_cancel
    (hp.trans (kinv_prod hb ha (dvd_pow_self b hk.ne')).symm)

theorem kinv_linear {b k x : ℕ} (hb : 0 < b) (hx : Nat.Coprime x b)
    (s y m : ℕ) (hs : 1 ≤ s) (hm : m ≤ k) (hms : m ≤ s+s) :
    (kinv b k (x+b^s*y) : ZMod (b^m)) =
      (kinv b k x : ZMod (b^m)) - ((b : ZMod (b^m))^s * y) *
        (kinv b k x : ZMod (b^m))^2 := by
  have hx' : Nat.Coprime (x+b^s*y) b := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by omega : s ≠ 0), zero_mul, add_zero]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hx
  have hu := kinv_prod hb hx (pow_dvd_pow b hm)
  have hv := kinv_prod hb hx' (pow_dvd_pow b hm)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hv
  let u := (kinv b k x : ZMod (b^m))
  let d := (b : ZMod (b^m))^s * y
  have hz : d^2 = 0 := by
    unfold d
    rw [mul_pow, sq ((b:ZMod (b^m))^s), ← pow_add, ← Nat.cast_pow, ← Int.cast_natCast,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast pow_dvd_pow b hms), zero_mul]
  have ht : ((x:ZMod (b^m))+d) * (u-d*u^2) = 1 := by
    change (x:ZMod (b^m)) * u = 1 at hu
    linear_combination (1-d*u)*hu - u^2*hz
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ hv).symm.trans
    (ZMod.inv_eq_of_mul_eq_one _ _ _ ht)

theorem kinv_cube {b k x : ℕ} (hb : 0 < b) (hk : 0 < k) (s : ℕ)
    (a : Fin b) (ha : Nat.Coprime a.val b) (hx : x % b = a.val) :
    (b : ZMod (b^(s+1)))^s * ((kinv b k x : ZMod (b^(s+1)))^3 -
      (kinv b k a.val : ZMod (b^(s+1)))^3) = 0 := by
  have h : ((kinv b k x ^ 3 - kinv b k a.val ^ 3 : ℤ) : ZMod b) = 0 := by
    rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, kinv_equal hb hk a ha hx, sub_self]
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_sub, hr,
    Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← pow_succ,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem kinv_shift {b k x : ℕ} (hb : 0 < b) (hk : 0 < k)
    (a : Fin b) (ha : Nat.Coprime a.val b) (hx : x % b = a.val)
    (s y : ℕ) (hs : 1 ≤ s) (hsk : s+1 ≤ k) (β : ℤ) :
    ((b^(s+1):ℕ):ℤ) ∣ -β * kinv b k (x+b^s*y)^2 - -β * kinv b k x^2 -
      ((b^s:ℕ):ℤ) * (2 * (β * kinv b k a.val^3)) * y := by
  have hl := kinv_linear (k:=k) hb (kinv_coprime a ha hx) s y (s+1) hs hsk (by omega)
  have hc := kinv_cube hb hk s a ha hx
  have hz : ((b:ZMod (b^(s+1)))^s)^2 = 0 := by
    rw [sq, ← pow_add, ← Nat.cast_pow, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast pow_dvd_pow b (by omega : s+1 ≤ s+s)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hl]
  linear_combination (2 * (β : ZMod (b^(s+1))) * y) * hc -
    ((β : ZMod (b^(s+1))) * (y : ZMod (b^(s+1)))^2 * (kinv b k x : ZMod (b^(s+1)))^4) * hz

theorem kloosterman_laws {b : ℕ} (hb : 3 ≤ b) (k : ℕ) (hk : 4 ≤ k)
    (a0 : Fin b) (ha : Nat.Coprime a0.val b) (β : ℤ) (hβ : Nat.Coprime β.natAbs b) :
    ∃ (Ψ : ℕ → ℤ) (v : ℤ),
      Laws b k 1 a0.val 0 (fun x : ℕ => β * (ZMod.val ((x : ZMod (b ^ k))⁻¹) : ℤ)) Ψ v := by
  have hb' : 0 < b := by omega
  have hk' : 0 < k := by omega
  refine ⟨fun x => -β * kinv b k x ^ 2, 2 * (β * kinv b k a0.val ^ 3), ?_, ?_, ?_⟩
  · have hu := kinv_prod hb' ha (dvd_pow_self b hk'.ne')
    have ha' : IsUnit (kinv b k a0.val : ZMod b) :=
      ⟨⟨_, (a0.val:ZMod b), (mul_comm _ _).trans hu, hu⟩, rfl⟩
    have hβ' : IsUnit (β : ZMod b) := by
      have h := (ZMod.isUnit_iff_coprime _ _).mpr hβ
      rcases Int.natAbs_eq β with h' | h'
      · rw [h', Int.cast_natCast]; exact h
      · rw [h', Int.cast_neg, Int.cast_natCast]; exact h.neg
    intro h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow] at hh
    have hz : ((2:ℤ) : ZMod b) = 0 :=
      (hβ'.mul (ha'.pow 3)).mul_right_cancel (hh.trans (zero_mul _).symm)
    have hd : b ∣ 2 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  · intro x y hx
    rw [pow_one] at hx
    have he := kinv_linear hb' (kinv_coprime a0 ha hx) (k-k/2) y k
      (by omega) le_rfl (by omega)
    change ((b^k:ℕ):ℤ) ∣ β * kinv b k (x+b^(k-k/2)*y) - β * kinv b k x -
      ((b^(k-k/2):ℕ):ℤ) * (-β * kinv b k x^2) * y
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he]
    ring
  · intro s hs hsk x y hx
    rw [pow_one] at hx
    exact kinv_shift hb' hk' a0 ha hx s y hs hsk β

end Shifted

end

section

namespace Shifted
open Finset Polynomial

theorem power_taylor (x : ℤ) (i : ℕ) :
    (x-1)^2 ∣ x^i - 1 - (x-1)*(i:ℤ) := by
  have h := integer_taylor (X^i) 1 (x-1)
  simpa only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, add_sub_cancel, add_sub_cancel_left, one_pow, mul_one] using h

theorem geom_p_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (x : ℤ) (hx : (p:ℤ) ∣ x-1) :
    (p:ℤ)^2 ∣ (∑ i ∈ range p, x^i) - p := by
  have hc : p ∣ ∑ i ∈ range p, i := by
    have h : p ∣ (∑ i ∈ range p, i) * 2 := by
      rw [sum_range_id_mul_two]
      exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp h).resolve_right
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi : (p:ℤ) ∣ ∑ i ∈ range p, (i:ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hc
  have h₁ : (p:ℤ)^2 ∣ ∑ i ∈ range p, (x^i - 1 - (x-1)*(i:ℤ)) :=
    Finset.dvd_sum fun i _ => (pow_dvd_pow_of_dvd hx 2).trans (power_taylor x i)
  have h₂ : (p:ℤ)^2 ∣ (x-1)*(∑ i ∈ range p, (i:ℤ)) := by
    rw [sq]
    exact mul_dvd_mul hx hi
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one] at h₁
  simpa only [sub_add_cancel] using dvd_add h₁ h₂

theorem exponent_coeff {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (g c : ℤ) (hg : g-1 = (p:ℤ)*c) (s : ℕ) :
    ∃ u : ℤ, g^(p^s)-1 = (p:ℤ)^(s+1)*u ∧ (p:ℤ) ∣ u-c := by
  induction s with
  | zero => exact ⟨c, by simpa using hg, by simp⟩
  | succ s ih =>
    obtain ⟨u, hu, huc⟩ := ih
    have hp₁ : (p:ℤ) ∣ g^(p^s)-1 := by
      rw [hu, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨w, hw⟩ := geom_p_sq hp hp3 _ hp₁
    refine ⟨(1+(p:ℤ)*w)*u, ?_, ?_⟩
    · rw [pow_succ p s, pow_mul, ← geom_sum_mul, hu,
        sub_eq_iff_eq_add.mp hw, pow_succ (p:ℤ) (s+1)]
      ring
    · obtain ⟨r, hr⟩ := huc
      refine ⟨w*u+r, ?_⟩
      linear_combination hr

theorem exponential_step {p s : ℕ} (g u : ℤ) (hu : g^(p^s)-1 = (p:ℤ)^(s+1)*u)
    (m : ℕ) (hm : m ≤ 2*(s+1)) (x y : ℕ) :
    (p:ℤ)^m ∣ g^(x+p^s*y) - g^x - (p:ℤ)^(s+1)*u*g^x*y := by
  have ht := power_taylor (g^(p^s)) y
  rw [hu, mul_pow] at ht
  have hdiv : (p:ℤ)^m ∣ (g^(p^s))^y - 1 - (p:ℤ)^(s+1)*u*y := by
    refine dvd_trans ?_ ht
    apply dvd_mul_of_dvd_left
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  rw [pow_add, pow_mul]
  convert dvd_mul_of_dvd_right hdiv (g^x) using 1
  ring

theorem exponential_residue {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (g c : ℤ) (hg : g-1 = (p:ℤ)*c) (s x y : ℕ) :
    (p:ℤ)^(s+2) ∣ g^(x+p^s*y) - g^x - (p:ℤ)^(s+1)*c*y := by
  obtain ⟨u,hu,huc⟩ := exponent_coeff hp hp3 g c hg s
  have h₁ := exponential_step g u hu (s+2) (by omega) x y
  have hx : (p:ℤ) ∣ g^x-1 := by
    rw [← geom_sum_mul, hg]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₂ : (p:ℤ) ∣ u*g^x-c := by
    convert dvd_add (dvd_mul_of_dvd_right hx u) huc using 1
    ring
  have h₃ : (p:ℤ)^(s+2) ∣ (p:ℤ)^(s+1)*(u*g^x-c)*y := by
    rw [pow_succ (p:ℤ) (s+1)]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h₂) _
  convert dvd_add h₁ h₃ using 1
  ring

theorem subgroup_laws {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (g : ℤ)
    (hg : (p:ℤ) ∣ (g-1)) (hg2 : ¬ ((p^2 : ℕ):ℤ) ∣ (g-1)) (k : ℕ) (β : ℤ)
    (hβ : Nat.Coprime β.natAbs p) :
    ∃ (Ψ : ℕ → ℤ) (v : ℤ), Laws p k 0 0 2 (fun x => β * g ^ x) Ψ v := by
  obtain ⟨c, hc⟩ := hg
  have hpc : ¬ (p:ℤ) ∣ c := by
    intro hd
    apply hg2
    rw [hc, Nat.cast_pow, sq]
    exact mul_dvd_mul_left _ hd
  have hβ' : ¬ (p:ℤ) ∣ β := by
    intro h
    exact (hp.coprime_iff_not_dvd.mp hβ.symm)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
  let s := k-k/2
  obtain ⟨u, hu, huc⟩ := exponent_coeff hp hp3 g c hc s
  have hpu : ¬ (p:ℤ) ∣ u := fun h => hpc (by simpa using dvd_sub h huc)
  have hpi := Nat.prime_iff_prime_int.mp hp
  refine ⟨fun x => β * (p:ℤ) * u * g^x, β*u*c, ?_, ?_, ?_⟩
  · intro h
    exact hpc ((hpi.dvd_or_dvd h).resolve_left (fun hh =>
      hpu ((hpi.dvd_or_dvd hh).resolve_left hβ')))
  · intro x y _
    have h := exponential_step g u hu k (by unfold s; omega) x y
    rw [Nat.cast_pow, Nat.cast_pow]
    convert dvd_mul_of_dvd_right h β using 1
    unfold s
    rw [pow_succ (p:ℤ)]
    ring
  · intro t _ _ x y _
    have h := exponential_residue hp hp3 g c hc t x y
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ (p:ℤ) (t+2)]
    convert mul_dvd_mul (dvd_mul_of_dvd_left h (β*u)) (dvd_refl (p:ℤ)) using 1
    rw [pow_succ (p:ℤ) (t+1)]
    ring

end Shifted

end

section

namespace Shifted
open Filter
open scoped Topology

theorem decay {b : ℕ} (hb : 3 ≤ b) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (D : ℕ) (hD : 0 < D) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ,
      r^(k/D) ≤ C * ((b^k:ℕ):ℝ)^(-η) := by
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb₀ : 0 < (b:ℝ) := by linarith
  have hc : Continuous (fun x : ℝ => ((b:ℝ)^x)^D * r) :=
    ((Real.continuous_const_rpow hb₀.ne').pow D).mul continuous_const
  have he : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ((b:ℝ)^x)^D * r < 1 := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hr')
  obtain ⟨η,hη,hq⟩ := (eventually_mem_nhdsWithin.and he).exists
  change 0 < η at hη
  refine ⟨r⁻¹, η, inv_pos.mpr hr, hη, ?_⟩
  intro k
  have hk : k ≤ D * ((k/D)+1) := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (k/D))).le
  have hu : 1 ≤ (b:ℝ)^η := Real.one_le_rpow hb' hη.le
  rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.rpow_pow_comm hb₀.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← one_div, le_div_iff₀ hr]
  calc
    _ = ((b:ℝ)^η)^k * r^((k/D)+1) := by rw [pow_succ]; ring
    _ ≤ ((b:ℝ)^η)^(D*((k/D)+1)) * r^((k/D)+1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hk) (by positivity)
    _ = (((b:ℝ)^η)^D * r)^((k/D)+1) := by rw [pow_mul, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) hq.le

end Shifted

end

section

namespace Shifted
open Finset
noncomputable section
variable {b k m L ν a M D : ℕ} {F Ψ : ℕ → ℤ} {v : ℤ} {ρ : ℝ}

theorem bounded_sum (hb : 3 ≤ b) (A : Finset (Fin b)) (k : ℕ) (F : ℕ → ℤ) (α : ℝ) :
    ‖∑ x ∈ allE hb A k, oscillation b k F α x‖ ≤ (A.card:ℝ)^k := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [osc_norm,card_allE]

theorem loss_count {d r : ℝ} (hd : 0 < d) (hr : d⁻¹ ≤ r)
    (ha : a ≤ L) (hL : L ≤ k) (B : ℕ) (hc : (B:ℝ) ≤ (M:ℝ) * d^(L-a)) :
    d^L * (d^(k-L) * r^a) + (B:ℝ) * d^(k-L) ≤
      (1+(M:ℝ)) * r^a * d^k := by
  have hp : d^L * d^(k-L) = d^k := by rw [← pow_add,Nat.add_sub_of_le hL]
  have hq : d^(L-a) ≤ r^a * d^L := by
    calc
      _ = (d⁻¹)^a * d^L := by
        rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hd.ne'), ← pow_add, Nat.sub_add_cancel ha]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
  calc
    _ ≤ d^L * (d^(k-L) * r^a) + ((M:ℝ) * (r^a * d^L)) * d^(k-L) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_left hq (by positivity))) (by positivity)) _
    _ = (1+(M:ℝ)) * r^a * (d^L * d^(k-L)) := by ring
    _ = _ := by rw [hp]

theorem bad_partition (hb : 3 ≤ b) {A : Finset (Fin b)} (hA : 2 ≤ A.card)
    (ha : a ≤ L) (hL : L ≤ k) (F : ℕ → ℤ) (α : ℝ) (bad : Finset ℕ)
    (hbad : bad.card ≤ M) {r : ℝ} (hr : (A.card:ℝ)⁻¹ ≤ r)
    (ht : ∀ d ∈ words A L, val d % b^a ∉ bad →
      ‖tailSum A k L (val d) F α‖ ≤ (A.card:ℝ)^(k-L) * r^a) :
    ‖∑ x ∈ allE hb A k, oscillation b k F α x‖ ≤
      (1+(M:ℝ)) * r^a * (A.card:ℝ)^k := by
  have hd : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hr0 : 0 < r := (inv_pos.mpr hd).trans_le hr
  let B := (words A L).filter (fun d => val d % b^a ∈ bad)
  have hc : B.card ≤ M * A.card^(L-a) := (count_bad A bad ha).trans (Nat.mul_le_mul_right _ hbad)
  rw [split_allE hb A hL]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ words A L, ((A.card:ℝ)^(k-L)*r^a +
          if val d % b^a ∈ bad then (A.card:ℝ)^(k-L) else 0) := by
      refine sum_le_sum fun d hm => ?_
      split
      · exact (plain _ _ _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
      · next h => rw [add_zero]; exact ht d hm h
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, words_card,
        nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow]
      exact loss_count hd hr ha hL B.card (by exact_mod_cast hc)

theorem polynomial_sum (hp : Nat.Prime b) (hb : 3 ≤ b)
    (A : Finset (Fin b)) (hA : 2 ≤ A.card) (hc : Works A ρ)
    (hp0 : 0 < ρ) (hp1 : ρ < 1)
    (f : Polynomial ℤ) (hD : 0 < D)
    (hbad : ∀ i : ℕ, 0 < i → ∃ bad : Finset ℕ, bad.card ≤ M ∧ ∀ x : ℕ,
      ((b^(D*i):ℕ):ℤ) ∣ ((Polynomial.derivative (Polynomial.derivative f)).eval (x:ℤ)) →
        x % b^i ∈ bad)
    (k : ℕ) (α : ℝ) :
    ‖∑ x ∈ allE hb A k, oscillation b k (fun x => f.eval (x:ℤ)) α x‖ ≤
      (1+(M:ℝ)) * (max (A.card:ℝ)⁻¹ ρ)^(k/(8*D)) * (A.card:ℝ)^k := by
  let a := k/(8*D)
  let L := D*a
  have ha : a ≤ L := Nat.le_mul_of_pos_left a hD
  have hk : 8*L ≤ k := by
    unfold L a
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  by_cases h0 : a = 0
  · change _ ≤ (1+(M:ℝ)) * (max (A.card:ℝ)⁻¹ ρ)^a * (A.card:ℝ)^k
    rw [h0,pow_zero,mul_one]
    refine (bounded_sum _ _ _ _ _).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by simp)
  obtain ⟨bad,hn,he⟩ := hbad a (Nat.pos_of_ne_zero h0)
  refine bad_partition hb hA ha (by omega) _ _ bad hn (le_max_left _ _) ?_
  intro d _ hd
  obtain ⟨ν,hν,Ψ,v,hs⟩ := polynomial_laws hp f k L (val d) (fun h => hd (he _ h))
  let m := k/2-(L+ν)
  have hm : k/2 = L+ν+m := by omega
  apply (tail_bound A hb hc (val_lt d) hs hm α).trans
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hp0.le hp1.le (show a ≤ m by omega)).trans
    (pow_le_pow_left₀ hp0.le (le_max_right _ _) _)) (by positivity)

end
end Shifted

end

section

namespace Shifted
open Finset
theorem prime_works {p : ℕ} (hp : Nat.Prime p) (hb : 3 ≤ p)
    (A : Finset (Fin p)) (ha : 2 ≤ A.card) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ Works A ρ := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp ha
  apply contract hb A i j hi hj
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro hd
  have he : (p:ℤ) ∣ (i.val:ℤ) - (j.val:ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have hmod : j.val ≡ i.val [MOD p] := Nat.modEq_iff_dvd.mpr he
  exact hne (Fin.ext (hmod.eq_of_lt_of_lt j.isLt i.isLt).symm)

end Shifted

open Shifted

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Vdp2KloostermanAndWeylCor : ((∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b), d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (a0 : Fin b), Nat.Coprime a0.1 b → ∀ (β : ℤ), Nat.Coprime β.natAbs b → ∀ (α : ℝ), let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A); ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α : ℂ) * (x : ℂ)) + (((β * (ZMod.val ((x : ZMod (b ^ k))⁻¹) : ℤ) : ℤ) : ℂ) / ((b ^ k : ℕ) : ℂ))))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧ (∀ (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : Finset (Fin p)), 2 ≤ A.card → ∀ (f : Polynomial ℤ), (∃ j : ℕ, 2 ≤ j ∧ ¬ ((p : ℤ) ∣ ((j * (j - 1) : ℕ) : ℤ) * f.coeff j)) → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (α : ℝ), let E := (Finset.range (p ^ k)).filter (fun x => ∀ j : Fin k, ⟨(x / p ^ j.1) % p, Nat.mod_lt _ (by omega)⟩ ∈ A); ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α : ℂ) * (x : ℂ)) + (((f.eval (x : ℤ) : ℤ) : ℂ) / ((p ^ k : ℕ) : ℂ))))‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧ (∀ (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (A : Finset (Fin p)), 2 ≤ A.card → ∀ (g : ℤ), ((p : ℤ) ∣ (g - 1)) → ¬ (((p ^ 2 : ℕ) : ℤ) ∣ (g - 1)) → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 6 ≤ k) (β : ℤ), Nat.Coprime β.natAbs p → ∀ (α : ℝ), let E := (Finset.range (p ^ k)).filter (fun x => ∀ j : Fin k, ⟨(x / p ^ j.1) % p, Nat.mod_lt _ (by omega)⟩ ∈ A); ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α : ℂ) * (x : ℂ)) + (((β * g ^ x : ℤ) : ℂ) / ((p ^ k : ℕ) : ℂ))))‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ))) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb A d1 d2 hd1 hd2 hd
    obtain ⟨ρ,hρ,hρ',hc⟩ := contract hb A d1 d2 hd1 hd2 hd
    obtain ⟨C,η,hC,hη,hr⟩ := decay hb hρ hρ' 8 (by omega)
    refine ⟨C,η,hC,hη,?_⟩
    intro k hk a0 ha β hβ α
    obtain ⟨Ψ,v,h⟩ := kloosterman_laws hb k hk a0 ha β hβ
    let F (x : ℕ) := β * (ZMod.val ((x : ZMod (b ^ k))⁻¹) : ℤ)
    change ‖∑ x ∈ fixedE hb A k a0, oscillation b k F α x‖ ≤
      C * ((b^k:ℕ):ℝ)^(-η) * ((fixedE hb A k a0).card : ℝ)
    rw [sum_fixedE hb A k (by omega),card_fixedE hb A k (by omega), Nat.cast_pow A.card]
    have ht := tail_bound A hb hc (by simpa using a0.isLt : a0.val < b^1) h
      (show k/2 = 1+0+(k/2-1) by omega) α
    refine ht.trans ?_
    rw [mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hρ.le hρ'.le
      (show k/8 ≤ k/2-1 by omega)).trans (hr k)) (by positivity)
  · intro p hp hb A ha f hf
    obtain ⟨ρ,hρ,hρ',hc⟩ := prime_works hp hb A ha
    obtain ⟨D,M,hD,hbad⟩ := polynomial_bad p hp f hf
    have hA : 1 < (A.card:ℝ) := by exact_mod_cast (show 1 < A.card from ha)
    have hr0 : 0 < max (A.card:ℝ)⁻¹ ρ := hρ.trans_le (le_max_right _ _)
    have hr1 : max (A.card:ℝ)⁻¹ ρ < 1 := max_lt (inv_lt_one_of_one_lt₀ hA) hρ'
    obtain ⟨C,η,hC,hη,hr⟩ := decay hb hr0 hr1 (8*D) (by omega)
    refine ⟨(1+M)*C,η,by positivity,hη,?_⟩
    intro k _ α
    change ‖∑ x ∈ allE hb A k, oscillation p k (fun x => f.eval (x:ℤ)) α x‖ ≤
      (1+(M:ℝ))*C * ((p^k:ℕ):ℝ)^(-η) * ((allE hb A k).card : ℝ)
    rw [card_allE,Nat.cast_pow A.card]
    refine (polynomial_sum hp hb A ha hc hρ hρ' f hD hbad k α).trans ?_
    rw [mul_assoc (1+(M:ℝ)) C _]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr k) (by positivity)) (by positivity)
  · intro p hp hb A ha g hg hg2
    obtain ⟨ρ,hρ,hρ',hc⟩ := prime_works hp hb A ha
    obtain ⟨C,η,hC,hη,hr⟩ := decay hb hρ hρ' 8 (by omega)
    refine ⟨C,η,hC,hη,?_⟩
    intro k hk β hβ α
    obtain ⟨Ψ,v,h⟩ := subgroup_laws hp hb g hg hg2 k β hβ
    let F (x : ℕ) := β * g^x
    change ‖∑ x ∈ allE hb A k, oscillation p k F α x‖ ≤
      C * ((p^k:ℕ):ℝ)^(-η) * ((allE hb A k).card : ℝ)
    rw [sum_allE,card_allE,Nat.cast_pow A.card]
    have ht := tail_bound A hb hc (show 0 < p^0 by simp) h (show k/2 = 0+2+(k/2-2) by omega) α
    simp only [tailSum,Nat.sub_zero,pow_zero,one_mul,zero_add] at ht
    refine ht.trans ?_
    rw [mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hρ.le hρ'.le
      (show k/8 ≤ k/2-2 by omega)).trans (hr k)) (by positivity)

end
