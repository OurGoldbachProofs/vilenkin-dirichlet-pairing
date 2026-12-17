import Mathlib
import Conjectures.Goldbach.VdpBAdicInverseDigitStep
import Conjectures.Goldbach.VdpDigitPairingMaster
import Conjectures.Goldbach.VdpMidpointLinearization
import Conjectures.Goldbach.VdpPairingStepContraction

namespace S6
def words {b : ℕ} (A : Finset (Fin b)) (m : ℕ) :=
  (Finset.univ : Finset (Fin m → Fin b)).filter fun w => ∀ i, w i ∈ A

def val {m b : ℕ} (w : Fin m → Fin b) : ℕ := ∑ i, (w i).val * b ^ i.val

def pack {m r b : ℕ} (a0 top : Fin b) (mid : Fin r → Fin b) (x y : Fin m → Fin b) : ℕ :=
  a0.val + b * val x + b^(m+1) * val mid +
  b^(m+1+r) * (val (fun i : Fin m => y i.rev) + b^m * top.val)

noncomputable def kernel {m b : ℕ} (v : ℤ) (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
    (f g : (Fin m → Fin b) → ℂ) (x y : Fin m → Fin b) : ℂ :=
  f x * g y * ∏ i : Fin m, (φ i (fun t => x ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) (y i) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * ((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℂ) / (b : ℂ))))
end S6

namespace S6
def WE (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b)) (k : ℕ) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun x => ⟨x % b, Nat.mod_lt _ (by omega)⟩ ∈ A0 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A)
end S6

namespace S6

open Finset

lemma wordBlocks {b : ℕ} (A : Finset (Fin b)) (m n : ℕ) (f : ℕ → ℂ) :
    (∑ w ∈ words A (m+n), f (val w)) =
      ∑ u ∈ words A m, ∑ v ∈ words A n, f (val u + b^m * val v) := by
  rw [← sum_product']
  symm
  let e := Fin.appendEquiv (α := Fin b) m n
  have hmem (uv : (Fin m → Fin b) × (Fin n → Fin b)) :
      e uv ∈ words A (m+n) ↔ uv ∈ words A m ×ˢ words A n := by
    change Fin.append uv.1 uv.2 ∈ _ ↔ _
    simp only [words, mem_product, mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
  refine sum_bij' (fun uv _ => e uv) (fun w _ => e.symm w)
    (fun uv h => (hmem uv).mpr h) ?_ (fun uv _ => e.symm_apply_apply uv)
    (fun w _ => e.apply_symm_apply w) ?_
  · intro w hw
    exact (hmem _).mp (by rw [e.apply_symm_apply]; exact hw)
  · rintro ⟨u, v⟩ _
    change f (val u + b^m * val v) = f (val (Fin.append u v))
    congr 1
    unfold val
    rw [Fin.sum_univ_add, mul_sum]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

lemma wordSingle {b : ℕ} (A : Finset (Fin b)) (f : ℕ → ℂ) :
    (∑ w ∈ words A 1, f (val w)) = ∑ d ∈ A, f d.val := by
  refine sum_bij' (fun w _ => w 0) (fun d _ => fun _ => d) ?_ ?_ ?_ (by simp) ?_
  · intro w hw
    exact (mem_filter.mp hw).2 0
  · intro d hd
    simp [words, hd]
  · intro w _
    funext i
    exact congrArg w (Subsingleton.elim (0 : Fin 1) i)
  · intro w _
    simp [val]

lemma wordRev {b : ℕ} (A : Finset (Fin b)) (m : ℕ) (f : ℕ → ℂ) :
    (∑ w ∈ words A m, f (val w)) = ∑ w ∈ words A m, f (val (fun i => w i.rev)) := by
  have hrev (w : Fin m → Fin b) (hw : w ∈ words A m) :
      (fun i : Fin m => w i.rev) ∈ words A m :=
    mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp hw).2 _⟩
  symm
  exact sum_bij' (fun w _ i => w i.rev) (fun w _ i => w i.rev) hrev hrev
    (by simp) (by simp) (fun _ _ => rfl)

lemma firstWord (b n : ℕ) (hb : 2 ≤ b) (A : Finset (Fin b)) (a0 : Fin b) (f : ℕ → ℂ) :
    let E := (Finset.range (b ^ (n+1))).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin n,
        ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A)
    (∑ i ∈ E, f i) = ∑ w ∈ words A n, f (a0.val + b * val w) := by
  intro E
  let e : (Fin (n+1) → Fin b) ≃ Fin (b^(n+1)) := finFunctionFinEquiv
  let c : (Fin n → Fin b) → Fin (n+1) → Fin b :=
    fun w => Fin.cons (α := fun _ => Fin b) a0 w
  have hc (w : Fin n → Fin b) : c w 0 = a0 := Fin.cons_zero _ _
  have hs (w : Fin n → Fin b) (i : Fin n) : c w i.succ = w i := Fin.cons_succ _ _ _
  have h0 (x : Fin (b^(n+1))) : (e.symm x 0).val = x.val % b := by
    change (x.val / b ^ (0 : Fin (n+1)).val) % b = x.val % b
    simp
  have hj (x : Fin (b^(n+1))) (i : Fin n) :
      e.symm x i.succ = ⟨(x.val / b^(i.val+1)) % b, Nat.mod_lt _ (by omega)⟩ := rfl
  have hE (x : Fin (b^(n+1))) : x.val ∈ E ↔
      e.symm x 0 = a0 ∧ (fun i : Fin n => e.symm x i.succ) ∈ words A n := by
    simp only [E, mem_filter, mem_range, x.isLt, true_and, words, mem_univ, ← h0,
      Fin.val_inj, hj]
  symm
  refine sum_bij (fun w _ => (e (c w)).val) ?_ ?_ ?_ ?_
  · intro w hw
    rw [hE, e.symm_apply_apply, hc]
    simpa only [hs, true_and]
  · intro w _ v _ hwv
    have he := e.injective (Fin.ext hwv)
    funext i
    rw [← hs w i, ← hs v i, he]
  · intro x hx
    let t : Fin (b^(n+1)) := ⟨x, mem_range.mp (mem_filter.mp hx).1⟩
    obtain ⟨ht, hw⟩ := (hE t).mp hx
    refine ⟨_, hw, ?_⟩
    have ht' : c (fun i : Fin n => e.symm t i.succ) = e.symm t := by
      funext i
      cases i using Fin.cases with
      | zero => exact (hc _).trans ht.symm
      | succ j => exact hs _ j
    rw [ht', e.apply_symm_apply]
  · intro w _
    change f _ = f (val (c w))
    congr 1
    unfold val
    rw [Fin.sum_univ_succ, mul_sum]
    simp only [hc, hs, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

lemma split (b k m r : ℕ) (hb : 2 ≤ b) (hk : 4 ≤ k) (he : k = m+1+r+(m+1))
    (A : Finset (Fin b)) (a0 : Fin b) (f : ℕ → ℂ) :
    let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1),
      ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A)
    (∑ i ∈ E, f i) = ∑ top ∈ A, ∑ mid ∈ words A r, ∑ x ∈ words A m, ∑ y ∈ words A m,
      f (pack a0 top mid x y) := by
  have he' : k = ((m+r)+m+1)+1 := by omega
  subst k
  rw [he']
  refine (firstWord b (m+r+m+1) hb A a0 f).trans ?_
  rw [wordBlocks A (m+r+m) 1 (fun t => f (a0.val + b*t)), sum_comm,
    wordSingle A (fun t => ∑ w ∈ words A (m+r+m), f (a0.val + b * (val w + b^(m+r+m)*t)))]
  apply sum_congr rfl
  intro top _
  let g := fun t => f (a0.val + b * (t + b^(m+r+m)*top.val))
  rw [wordBlocks A (m+r) m g, wordBlocks A m r
    (fun t => ∑ w ∈ words A m, g (t + b^(m+r)*val w)), sum_comm]
  apply sum_congr rfl
  intro mid _
  apply sum_congr rfl
  intro x _
  rw [wordRev A m (fun t => g (val x + b^m*val mid + b^(m+r)*t))]
  apply sum_congr rfl
  intro y _
  unfold g pack
  congr 1
  simp only [pow_add, pow_one]
  ring

end S6

namespace S6
open Complex

-- Adapted from the verified MidVDP.prim proof in VdpMidpointLinearization.
-- We only need the character not to descend one whole base level.
lemma descend (N T K : ℕ) (hK : K = T * N) (hk : 0 < K)
    (χ : DirichletCharacter ℂ K) (c : ℤ)
    (hf : ∀ z : ℤ, χ (1 + (T : ZMod K) * (z : ZMod K)) =
      exp (2 * (Real.pi : ℂ) * I * ((c : ℂ) * z / N)))
    (p m : ℕ) (hm : N = p*m) (hc : (p:ℤ) ∣ c) : χ.FactorsThrough (T*m) := by
  have : NeZero K := ⟨hk.ne'⟩
  have hd : K = T * m * p := by rw [hK, hm]; ring
  have hdv : T * m ∣ K := ⟨p, hd⟩
  have hfct : χ.FactorsThrough (T*m) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdv]
    intro x hx
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, ← ZMod.natCast_val x.val,
      Units.val_one] at hx
    let a : ℤ := x.val.val
    have ha : ((a-1 : ℤ) : ZMod (T*m)) = 0 := by simp only [a, Int.cast_sub, Int.cast_natCast, Int.cast_one, hx, sub_self]
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    have hx' : x.val = 1 + (T : ZMod K) * (((m : ℤ)*u : ℤ) : ZMod K) := by
      have he : a = 1 + (T*m : ℕ) * u := by linarith
      calc
        _ = (a : ZMod K) := by simp [a]
        _ = _ := by rw [he]; push_cast; ring
    rw [hx', hf]
    obtain ⟨v,hv⟩ := hc
    refine exp_eq_one_iff.mpr ⟨v*u, ?_⟩
    have hn : N ≠ 0 := by intro e; rw [e, mul_zero] at hK; omega
    have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    rw [hv, hm]
    push_cast
    ring
  exact hfct

lemma warMid : (∀ (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)), let n := k / 2; let t := k - n; ∃ c : ℤ, (¬ DirichletCharacter.FactorsThrough χ (b^(k-1)) → ¬ (b:ℤ) ∣ c) ∧ ∀ (a u y : ℤ), (a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1 → χ ((a + ((b ^ t : ℕ) : ℤ) * y : ℤ) : ZMod (b ^ k)) = χ (a : ZMod (b ^ k)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * u * y : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ)))) := by
  intro b k hb hk χ n t
  have hn : 0 < n := by unfold n; omega
  have ht : n ≤ t := by unfold t n; omega
  have hK : b^k = b^t * b^n := by rw [← pow_add, show t+n=k by unfold t; omega]
  obtain ⟨c, hf⟩ := MidVDP.phase (b^n) (b^t) (b^k) (by positivity) (pow_dvd_pow b ht) hK χ
  have hn' : b^n = b * b^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hm : b^(k-1) = b^t * b^(n-1) := by rw [← pow_add, show t+(n-1)=k-1 by unfold t; omega]
  refine ⟨c, fun hp hc => hp (by rw [hm]; exact descend _ _ _ hK (by positivity) χ c hf b _ hn' hc), ?_⟩
  intro a u y h
  have hz : ((a*u-1 : ℤ) : ZMod (b^n)) = 0 := by push_cast; rw [h, sub_self]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have he : ((a + (b^t : ℕ)*y : ℤ) : ZMod (b^k)) =
      (a : ZMod (b^k)) * (1 + ((b^t : ℕ) : ZMod (b^k)) * ((u*y : ℤ) : ZMod (b^k))) := by
    rw [← Int.cast_natCast (R := ZMod (b^k)) (b^t), ← Int.cast_mul, ← Int.cast_one, ← Int.cast_add,
        ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨w*y, ?_⟩
    rw [hK, Nat.cast_mul]
    linear_combination ((b^t : ℕ) : ℤ) * y * hw
  rw [he, map_mul, hf]
  push_cast
  ring_nf

end S6

namespace S6
lemma warTop (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b^k))
    (hχ : ¬ χ.FactorsThrough (b^(k-1))) (x y : ℕ) (hx : IsUnit (x : ZMod (b^k)))
    (d : ℤ) (hd : d.natAbs.Coprime b) (he : (x:ℤ) - y = ((b^(k-1):ℕ):ℤ) * d) :
    χ (x : ZMod (b^k)) ≠ χ (y : ZMod (b^k)) := by
  have : NeZero b := ⟨by omega⟩
  let T := b^(k-1)
  have hK : b^k = T * b := by unfold T; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨c,hf⟩ := MidVDP.phase b T (b^k) (by omega)
    (dvd_pow_self _ (by omega)) hK χ
  let u := ((x : ZMod (b^k))⁻¹).val
  have hu : (x : ZMod (b^k)) * u = 1 := by
    dsimp only [u]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hx
  have huc : u.Coprime b :=
    ((ZMod.isUnit_iff_coprime u (b^k)).mp
      (isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hu⟩)).of_dvd_right
      (dvd_pow_self _ (by omega))
  let w := -(d * (u:ℤ))
  have hw : w.natAbs.Coprime b := by
    simpa only [w,Int.natAbs_neg, Int.natAbs_mul,Int.natAbs_natCast] using hd.mul_left huc
  have hy : (y : ZMod (b^k)) = (x : ZMod (b^k)) * (1 + T * (w : ZMod (b^k))) := by
    have hz := congrArg (fun i : ℤ => (i:ZMod (b^k))) he
    change ((↑x - ↑y : ℤ) : ZMod (b^k)) = (((T:ℤ)*d : ℤ) : ZMod (b^k)) at hz
    dsimp only [w]
    push_cast at hz ⊢
    linear_combination -hz + (T:ZMod (b^k)) * d * hu
  intro h
  rw [hy,map_mul, hf] at h
  have hex := (hx.map χ).mul_left_cancel ((mul_one _).trans h)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hex.symm
  have h0 : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hq : (c:ℂ)*w / (b:ℂ) = n := mul_left_cancel₀ hπ (hn.trans (mul_comm _ _))
  have hcb : (b:ℤ) ∣ c*w := by
    refine ⟨n, ?_⟩
    exact_mod_cast ((div_eq_iff h0).mp hq).trans (mul_comm _ _)
  have hc : (b:ℤ) ∣ c := by
    rw [← Int.natAbs_dvd_natAbs] at hcb ⊢
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hcb
    rw [Int.natAbs_natCast]
    exact hw.symm.dvd_of_dvd_mul_right hcb
  apply hχ
  simpa [T] using descend b T (b^k) hK (by positivity) χ c hf b 1 (by simp) hc
end S6

namespace S6

open Finset

lemma war_sum_words (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b)) (k : ℕ) (hk : 1 ≤ k)
    (f : ℕ → ℂ) : (∑ x ∈ WE b hb A A0 k, f x) =
      ∑ a ∈ A0, ∑ w ∈ words A (k-1), f (a.val + b * val w) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let g := fun x : ℕ => (⟨x % b, Nat.mod_lt _ (by omega)⟩ : Fin b)
  have hm : ∀ x ∈ WE b hb A A0 (n+1), g x ∈ A0 :=
    fun _ hx => (mem_filter.mp hx).2.1
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun a ha => ?_
  refine Eq.trans ?_ (firstWord b n hb A a f)
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  change (x ∈ (WE b hb A A0 (n+1)).filter (fun y => g y = a)) ↔ _
  simp only [WE, mem_filter]
  have he : g x = a ↔ x % b = a.val := Fin.ext_iff
  constructor
  · rintro ⟨⟨h1, _, h2⟩, h3⟩
    exact ⟨h1, he.mp h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    have hg : g x ∈ A0 := (he.mpr h2).symm ▸ ha
    exact ⟨⟨h1, hg, h3⟩, he.mpr h2⟩

private lemma war_lift (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b))
    (k t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) (f : ZMod (b^t) → ℂ) :
    (∑ x ∈ WE b hb A A0 k, f x) = ((words A (k-t)).card : ℂ) *
      ∑ x ∈ WE b hb A A0 t, f x := by
  rw [war_sum_words b hb A A0 k (ht.trans htk), war_sum_words b hb A A0 t ht,
    show k-1 = t-1+(k-t) by omega, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [wordBlocks A (t-1) (k-t) (fun n => f ↑(a.val + b*n)), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (v : Fin (k-t) → Fin b) :
      ((a.val + b * (val u + b^(t-1)*val v) : ℕ) : ZMod (b^t)) =
        ((a.val + b * val u : ℕ) : ZMod (b^t)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel ht,
      Nat.cast_add, Nat.cast_add, Nat.cast_mul (b^t), ZMod.natCast_self, zero_mul, add_zero,
      Nat.cast_add]
  simp only [he, sum_const, nsmul_eq_mul]

lemma warUnit (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b))
    (ha : ∀ a0 ∈ A0, Nat.Coprime a0.val b) (k : ℕ) (hk : 1 ≤ k)
    (x : ℕ) (hx : x ∈ WE b hb A A0 k) : IsUnit (x : ZMod (b^k)) := by
  have _ := hk
  have hc : Nat.Coprime (x % b) b := ha _ (mem_filter.mp hx).2.1
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
  exact hc

lemma warReduce (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b))
    (ha : ∀ a0 ∈ A0, Nat.Coprime a0.val b) (k t : ℕ) (ht : 1 ≤ t) (hk : t ≤ k)
    (χ : DirichletCharacter ℂ (b^t)) (R : ℝ)
    (h : ‖∑ x ∈ WE b hb A A0 t, χ (x : ZMod (b^t))‖ ≤ R * ((WE b hb A A0 t).card:ℝ)) :
    ‖∑ x ∈ WE b hb A A0 k, (DirichletCharacter.changeLevel (pow_dvd_pow b hk) χ)
      (x : ZMod (b^k))‖ ≤ R * ((WE b hb A A0 k).card:ℝ) := by
  have he : (∑ x ∈ WE b hb A A0 k, (DirichletCharacter.changeLevel (pow_dvd_pow b hk) χ)
        (x : ZMod (b^k))) = ∑ x ∈ WE b hb A A0 k, χ (x : ZMod (b^t)) := by
    refine sum_congr rfl fun x hx => ?_
    have hc := (ZMod.isUnit_iff_coprime x (b^k)).mp
      (warUnit b hb A A0 ha k (ht.trans hk) x hx)
    simpa only [Int.cast_natCast] using
      χ.changeLevel_eq_cast_of_dvd' (pow_dvd_pow b hk) hc.isCoprime
  have hcard : ((WE b hb A A0 k).card : ℝ) =
      ((words A (k-t)).card : ℝ) * ((WE b hb A A0 t).card : ℝ) := by
    have hc := war_lift b hb A A0 k t ht hk (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hc
    exact_mod_cast hc
  rw [he, war_lift b hb A A0 k t ht hk χ, norm_mul, Complex.norm_natCast, hcard,
    mul_left_comm R]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end S6

namespace S6

open Finset

private lemma war_lt_card {α : Type} (S : Finset α) (f : α → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x y : α) (hx : x ∈ S) (hy : y ∈ S) (hne : f x ≠ f y) :
    ‖∑ z ∈ S, f z‖ < (S.card : ℝ) := by
  classical
  have hxy : x ≠ y := fun h => hne (congrArg f h)
  have hp : ({x,y} : Finset α) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have hnorm : ‖f x + f y‖ < 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hf y) 2
    have h3 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    nlinarith [parallelogram_law_with_norm ℝ (f x) (f y)]
  have hrest : ‖∑ z ∈ S \ {x,y}, f z‖ ≤ ((S \ {x,y}).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := S \ {x,y}) (fun z _ => hf z)
  have hcard := card_sdiff_add_card_eq_card hp
  rw [card_pair hxy] at hcard
  rw [← sum_sdiff hp, sum_pair hxy]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hrest hnorm).trans_eq
    (by exact_mod_cast hcard))

private lemma war_one (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b))
    (hsep : ∀ χ : DirichletCharacter ℂ b, χ ≠ 1 →
      ∃ a1 ∈ A0, ∃ a2 ∈ A0, χ (a1.val : ZMod b) ≠ χ (a2.val : ZMod b))
    (χ : DirichletCharacter ℂ (b^1)) (hχ : ¬ χ.FactorsThrough (b^(1-1))) :
    ‖∑ x ∈ WE b hb A A0 1, χ (x : ZMod (b^1))‖ < ((WE b hb A A0 1).card:ℝ) := by
  revert χ
  rw [pow_one]
  simp only [Nat.sub_self, pow_zero, DirichletCharacter.factorsThrough_one_iff]
  intro ψ hψ
  obtain ⟨a1, h1, a2, h2, hn⟩ := hsep ψ hψ
  have hmem (a : Fin b) (ha : a ∈ A0) : a.val ∈ WE b hb A A0 1 := by
    simp [WE, a.isLt, Nat.mod_eq_of_lt a.isLt, ha]
  exact war_lt_card _ (fun x : ℕ => ψ (x : ZMod b)) (fun _ => ψ.norm_le_one _)
    a1.val a2.val (hmem _ h1) (hmem _ h2) hn

private def topWord {b : ℕ} (n : ℕ) (d a : Fin b) : Fin (n+1) → Fin b :=
  Fin.snoc (fun _ => d) a

private lemma topWord_mem {b : ℕ} (n : ℕ) (d a : Fin b) (A : Finset (Fin b))
    (hd : d ∈ A) (ha : a ∈ A) : topWord n d a ∈ words A (n+1) := by
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa [topWord] using ha
  | cast j => simpa [topWord] using hd

private lemma topWord_val {b : ℕ} (n : ℕ) (d a : Fin b) :
    val (topWord n d a) = val (fun _ : Fin n => d) + a.val * b^n := by
  simp only [val, Fin.sum_univ_castSucc, topWord, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.val_last, Fin.val_castSucc]

lemma warStrict (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b))
    (d1 d2 : Fin b) (h1 : d1 ∈ A) (h2 : d2 ∈ A)
    (hd : Nat.Coprime ((d1.val:ℤ)-d2.val).natAbs b)
    (hne : A0.Nonempty) (ha : ∀ a0 ∈ A0, Nat.Coprime a0.val b)
    (hsep : ∀ χ : DirichletCharacter ℂ b, χ ≠ 1 →
      ∃ a1 ∈ A0, ∃ a2 ∈ A0, χ (a1.val : ZMod b) ≠ χ (a2.val : ZMod b))
    (k : ℕ) (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (b^k))
    (hχ : ¬ χ.FactorsThrough (b^(k-1))) :
    ‖∑ x ∈ WE b hb A A0 k, χ (x : ZMod (b^k))‖ < ((WE b hb A A0 k).card:ℝ) := by
  by_cases hk1 : k = 1
  · subst k
    exact war_one b hb A A0 hsep χ hχ
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n+2 := ⟨k-2, by omega⟩
  obtain ⟨a, ha0⟩ := hne
  let S := A0 ×ˢ words A (n+1)
  let encode := fun z : Fin b × (Fin (n+1) → Fin b) => z.1.val + b * val z.2
  let x := (a, topWord n d1 d1)
  let y := (a, topWord n d1 d2)
  have hx : x ∈ S := mem_product.mpr ⟨ha0, topWord_mem n d1 d1 A h1 h1⟩
  have hy : y ∈ S := mem_product.mpr ⟨ha0, topWord_mem n d1 d2 A h1 h2⟩
  have hu : IsUnit (encode x : ZMod (b^(n+2))) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact (Nat.coprime_add_mul_left_right b a.val _).mpr (ha a ha0).symm
  have hdif : (encode x:ℤ) - encode y = ((b^(n+2-1):ℕ):ℤ) * ((d1.val:ℤ) - d2.val) := by
    dsimp only [encode, x, y]
    rw [topWord_val, topWord_val, show n+2-1 = n+1 by omega, pow_succ]
    push_cast
    ring
  have hxy := warTop b (n+2) hb (by omega) χ hχ (encode x) (encode y) hu _ hd hdif
  have hcard : ((WE b hb A A0 (n+2)).card : ℝ) = (S.card : ℝ) := by
    have he := war_sum_words b hb A A0 (n+2) hk (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    rw [show S.card = A0.card * (words A (n+1)).card by exact card_product _ _]
    exact_mod_cast he
  rw [hcard, war_sum_words b hb A A0 (n+2) hk, ← sum_product']
  exact war_lt_card S (fun z => χ (encode z : ZMod (b^(n+2)))) (fun _ => χ.norm_le_one _)
    x y hx hy hxy

end S6

namespace S6

lemma warHeight (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ (b^k)) (hne : χ ≠ 1) :
    ∃ (t : ℕ) (_ht : 1 ≤ t) (htk : t ≤ k) (ψ : DirichletCharacter ℂ (b^t)),
      ¬ ψ.FactorsThrough (b^(t-1)) ∧ χ = DirichletCharacter.changeLevel (pow_dvd_pow b htk) ψ ∧
      χ.FactorsThrough (b^t) ∧ χ.conductor ≤ b^t ∧ 0 < χ.conductor := by
  classical
  have : NeZero (b^k) := ⟨by positivity⟩
  have hw : ∃ t : ℕ, 1 ≤ t ∧ χ.FactorsThrough (b^t) :=
    ⟨k, hk, DirichletCharacter.FactorsThrough.same_level χ⟩
  let t := Nat.find hw
  obtain ⟨ht, hfac⟩ := Nat.find_spec hw
  have htk : t ≤ k := Nat.find_min' hw ⟨hk, DirichletCharacter.FactorsThrough.same_level χ⟩
  refine ⟨t, ht, htk, hfac.χ₀, ?_, hfac.eq_changeLevel, hfac,
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfac),
    Nat.pos_of_ne_zero χ.conductor_ne_zero⟩
  rintro ⟨hd, ψ, hψ⟩
  have hdown : χ.FactorsThrough (b^(t-1)) := by
    refine ⟨hd.trans hfac.dvd, ψ, ?_⟩
    rw [DirichletCharacter.changeLevel_trans ψ hd hfac.dvd, ← hψ]
    exact hfac.eq_changeLevel
  by_cases h : t = 1
  · rw [h, Nat.sub_self, pow_zero] at hdown
    exact hne ((DirichletCharacter.factorsThrough_one_iff χ).mp hdown)
  · change 1 ≤ t at ht
    exact Nat.find_min hw (show t-1 < t by omega) ⟨by omega, hdown⟩

end S6

namespace S6

open Finset
noncomputable section

lemma words_card {b : ℕ} (A : Finset (Fin b)) (m : ℕ) :
    (words A m).card = A.card ^ m := by
  have he : words A m = Fintype.piFinset (fun _ : Fin m => A) := by
    ext x
    simp [words, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const]

private def phaseMaster (b : ℕ) (s : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) / (b : ℂ)))

private lemma phaseMaster_mod (b : ℕ) (hb : 2 ≤ b) (s : ℤ) :
    phaseMaster b s = phaseMaster b (s % (b:ℤ)) := by
  have h0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (((s % (b:ℤ)) : ℤ) : ℂ) + (b : ℂ) * (((s / (b:ℤ)) : ℤ) : ℂ) = (s:ℂ) := by
    exact_mod_cast Int.emod_add_mul_ediv s b
  unfold phaseMaster
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨s / (b:ℤ), ?_⟩
  rw [← he]
  field_simp

private lemma phaseMaster_ne (b : ℕ) (hb : 2 ≤ b) (s : ℤ)
    (hs : s ∈ Ioo 0 (b:ℤ)) : phaseMaster b s ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have h0 : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hq : (s:ℂ) / (b:ℂ) = n := mul_left_cancel₀ hπ (hn.trans (mul_comm _ _))
  have hd : (b:ℤ) ∣ s := by
    refine ⟨n, ?_⟩
    exact_mod_cast ((div_eq_iff h0).mp hq).trans (mul_comm _ _)
  have hs' := mem_Ioo.mp hs
  exact hs'.1.ne' (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (Int.natAbs_lt_natAbs_of_nonneg_of_lt hs'.1.le hs'.2))

private lemma uniformMaster (b : ℕ) (hb : 2 ≤ b) (L : ℝ) (hL : 0 < L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s : ℤ, (¬ b ∣ s.natAbs) →
      1 - L * ‖(1:ℂ) - phaseMaster b s‖^2 ≤ ρ^2 := by
  let F := fun s : ℤ => L * ‖(1:ℂ) - phaseMaster b s‖^2
  have hne : (Ioo 0 (b:ℤ)).Nonempty := ⟨1, mem_Ioo.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨s₀, hs₀, hmin⟩ := exists_min_image _ F hne
  have hpos : 0 < F s₀ := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (phaseMaster_ne b hb s₀ hs₀).symm)))
  let R := max (1/2 : ℝ) (1 - F s₀)
  have hr : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)
  refine ⟨Real.sqrt R, Real.sqrt_pos.2 hr, (Real.sqrt_lt' zero_lt_one).2 ?_, ?_⟩
  · rw [one_pow]
    exact max_lt (by norm_num) (by linarith only [hpos])
  · intro s hs
    have hn : s % (b:ℤ) ≠ 0 := by
      intro he
      exact hs (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero he))
    have hm : s % (b:ℤ) ∈ Ioo 0 (b:ℤ) := by
      have := Int.emod_nonneg s (show (b:ℤ) ≠ 0 by omega)
      exact mem_Ioo.mpr ⟨by omega, Int.emod_lt_of_pos _ (by omega)⟩
    rw [Real.sq_sqrt hr.le, phaseMaster_mod b hb s]
    exact (sub_le_sub_left (hmin _ hm) 1).trans (le_max_right _ _)

private def massMaster {b : ℕ} (A : Finset (Fin b)) (d : Fin b) : ℝ :=
  if d ∈ A then (A.card : ℝ)⁻¹ else 0

private lemma massMaster_sum {b : ℕ} (A : Finset (Fin b)) (ha : A.Nonempty) :
    ∑ d, massMaster A d = 1 := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  simp only [massMaster, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

private lemma massMaster_word {b m : ℕ} (A : Finset (Fin b)) (x : Fin m → Fin b) :
    (∏ i, massMaster A (x i)) =
      if x ∈ words A m then ((words A m).card : ℝ)⁻¹ else 0 := by
  by_cases hx : x ∈ words A m
  · have he := (mem_filter.mp hx).2
    rw [ite_eq_left hx, words_card]
    simp [massMaster, he]
  · rw [ite_eq_right hx]
    simp only [words, mem_filter, mem_univ, true_and, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma stripMaster {b m : ℕ} (A : Finset (Fin b)) (ha : A.Nonempty)
    (F : (Fin m → Fin b) → (Fin m → Fin b) → ℂ) :
    (∑ x ∈ words A m, ∑ y ∈ words A m, F x y) =
      ((words A m).card : ℂ)^2 *
      ∑ x, ∑ y, (((∏ i, massMaster A (x i) * massMaster A (y i)) : ℝ) : ℂ) * F x y := by
  have hw : ((words A m).card : ℂ) ≠ 0 := by
    rw [words_card]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (card_pos.mpr ha).ne')
  have he : words A m = univ.filter (fun x => x ∈ words A m) := by
    ext x; simp
  conv_lhs =>
    rw [he, sum_filter]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ words A m
  · rw [ite_eq_left hx, sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, massMaster_word, massMaster_word, ite_eq_left hx]
    by_cases hy : y ∈ words A m
    · rw [ite_eq_left hy, ite_eq_left hy]
      push_cast
      field_simp
    · simp [hy]
  · simp [prod_mul_distrib, massMaster_word, hx]

lemma masterWar (b : ℕ) (hb : 2 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b)
    (h1 : d1 ∈ A) (h2 : d2 ∈ A) (hd : Nat.Coprime ((d1.val:ℤ)-d2.val).natAbs b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (v : ℤ), (¬ b ∣ v.natAbs) →
      ∀ (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
        (f g : (Fin m → Fin b) → ℂ),
      (∀ i t z, ‖φ i t z‖ ≤ 1) → (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∑ x ∈ words A m, ∑ y ∈ words A m, kernel v φ f g x y‖ ≤
        ρ ^ m * ((words A m).card : ℝ)^2 := by
  have ha : A.Nonempty := ⟨d1, h1⟩
  have hn := card_pos.mpr ha
  have hp : ∀ d, 0 ≤ massMaster A d := by
    intro d
    unfold massMaster
    split <;> positivity
  have hm := massMaster_sum A ha
  let L := massMaster A d1 * massMaster A d2 * massMaster A d1 * massMaster A d2
  have hL : 0 < L := by
    simp only [L, massMaster, ite_eq_left h1, ite_eq_left h2]
    positivity
  obtain ⟨ρ, hρ, hρ', hu⟩ := uniformMaster b hb L hL
  refine ⟨ρ, hρ, hρ', ?_⟩
  intro m v hv φ f g hφ hf hg
  let s := v * ((d1.val : ℤ) - d2.val) * ((d1.val : ℤ) - d2.val)
  have hs : ¬ b ∣ s.natAbs := by
    unfold s
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact fun h => hv (hd.symm.dvd_of_dvd_mul_right (hd.symm.dvd_of_dvd_mul_right h))
  have hstep := (Conjectures.Goldbach.VdpPairingStepContraction b (by omega)
    (massMaster A) (massMaster A) v hp hp hm hm).2 d1 d2 d1 d2
  have hfull := Conjectures.Goldbach.VdpDigitPairingMaster b m (by omega)
    (fun _ => massMaster A) (fun _ => massMaster A) (fun _ => ρ) v
    (fun _ => hp) (fun _ => hp) (fun _ => hm) (fun _ => hm) (fun _ => hρ.le)
    (fun _ x => (hstep x).trans
      (mul_le_mul_of_nonneg_right (hu s hs) (sum_nonneg fun _ _ => sq_nonneg _)))
    φ f g hφ hf hg
  rw [stripMaster A ha (kernel v φ f g), norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [kernel, mul_assoc, prod_const, card_univ, Fintype.card_fin] using hfull

end
end S6

namespace S6

private lemma phase_isUnit (z : ℤ) (b : ℕ) :
    IsUnit (z : ZMod b) ↔ z.natAbs.Coprime b := by
  cases z with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n b
  | negSucc n =>
    rw [Int.natAbs_negSucc, ← ZMod.isUnit_iff_coprime, Int.cast_negSucc]
    exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

private lemma phase_inv {z : ℤ} {b : ℕ} (h : z.natAbs.Coprime b) :
    ∃ u : ℤ, (z : ZMod b) * (u : ZMod b) = 1 := by
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((z : ZMod b)⁻¹)
  exact ⟨u, by rw [hu]; exact ZMod.mul_inv_of_unit _ ((phase_isUnit z b).mpr h)⟩

private lemma phase_conj (t : ℤ) (n : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) / (n : ℂ)))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) / (n : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

variable {m b : ℕ}

private def phaseLeft (a0 : Fin b) (x : Fin m → Fin b) : Fin (m + 1) → Fin b :=
  Fin.cons a0 x

private def phaseRight (top : Fin b) (y : Fin m → Fin b) : Fin (m + 1) → Fin b :=
  Fin.snoc (fun i : Fin m => y i.rev) top

private lemma phase_left_val (a0 : Fin b) (x : Fin m → Fin b) :
    (∑ i, (((phaseLeft a0 x i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ))) =
      ((a0.val + b * val x : ℕ) : ℤ) := by
  rw [Fin.sum_univ_succ]
  simp only [phaseLeft, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, Nat.cast_one, mul_one, val, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    Nat.cast_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

private lemma phase_right_val (top : Fin b) (y : Fin m → Fin b) :
    (∑ i, (((phaseRight top y i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ))) =
      ((val (fun i : Fin m => y i.rev) + b ^ m * top.val : ℕ) : ℤ) := by
  rw [Fin.sum_univ_castSucc]
  simp only [phaseRight, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    val, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  ring

private lemma phase_pre (a0 : Fin b) (x : Fin m → Fin b) (i : Fin m) :
    (fun j : Fin (i.val + 1) => (phaseLeft a0 x ⟨j.val, by omega⟩).val) =
      (fun j => (phaseLeft a0 (fun t : Fin i.val =>
        x ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) j).val) := by
  funext j
  refine Fin.cases ?_ (fun t => ?_) j
  · rfl
  · rfl

private lemma phase_rev (top : Fin b) (y : Fin m → Fin b) (i : Fin m) :
    phaseRight top y ⟨m + 1 - 2 - i.val, by omega⟩ = y i := by
  rw [show (⟨m + 1 - 2 - i.val, by omega⟩ : Fin (m+1)) = i.rev.castSucc by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_rev]
    omega]
  simp [phaseRight]

private lemma phase_succ (a0 : Fin b) (x : Fin m → Fin b) (i : Fin m) :
    phaseLeft a0 x ⟨i.val + 1, by omega⟩ = x i :=
  Fin.cons_succ (α := fun _ => Fin b) a0 x i

private lemma phase_last (top : Fin b) (y : Fin m → Fin b) :
    phaseRight top y ⟨m + 1 - 1, by omega⟩ = top :=
  Fin.snoc_last (α := fun _ => Fin b) top (fun i : Fin m => y i.rev)

private lemma phaseWar (b k m r : ℕ) (hb : 2 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1)
    (hr : k = m + 1 + r + (m + 1)) (h0 : ℤ) (a0 : Fin b)
    (ha : Nat.Coprime ((a0.val : ℤ) + h0).natAbs b)
    (χ : DirichletCharacter ℂ (b ^ k)) (hχ : ¬ DirichletCharacter.FactorsThrough χ (b ^ (k-1)))
    (top : Fin b) (mid : Fin r → Fin b) :
    ∃ (v : ℤ) (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
      (f g : (Fin m → Fin b) → ℂ),
      (¬ b ∣ v.natAbs) ∧ (∀ i t z, ‖φ i t z‖ ≤ 1) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x y : Fin m → Fin b,
        starRingEnd ℂ (χ ((((pack a0 top mid x y : ℕ) : ℤ) + h0 : ℤ) : ZMod (b ^ k))) =
          kernel v φ f g x y := by
  obtain ⟨c, hc, hlin⟩ := warMid
    b k (by omega) (by omega) χ
  have ht : k - (m + 1) = m + 1 + r := by omega
  rw [hm, ht] at hlin
  let H := h0 + ((b ^ (m + 1) * val mid : ℕ) : ℤ)
  have hH : ((a0.val : ℤ) + H).natAbs.Coprime b := by
    rw [← phase_isUnit]
    have hmod : (((a0.val : ℤ) + H : ℤ) : ZMod b) =
        (((a0.val : ℤ) + h0 : ℤ) : ZMod b) := by
      dsimp only [H]
      push_cast
      rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m)]
      ring
    rw [hmod, phase_isUnit]
    exact ha
  obtain ⟨v, hv⟩ := phase_inv hH
  have hvc : v.natAbs.Coprime b := by
    rw [← phase_isUnit]
    exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hv⟩
  obtain ⟨φ, ψ, hφ, hψ, hstep⟩ := Conjectures.Goldbach.VdpBAdicInverseDigitStep
    b (m + 1) (by omega) (by omega) c H a0.val a0.isLt hH v hv
  let L := fun x : Fin m → Fin b => H + ((a0.val + b * val x : ℕ) : ℤ)
  let Y := fun y : Fin m → Fin b =>
    ((val (fun i : Fin m => y i.rev) + b ^ m * top.val : ℕ) : ℤ)
  let Φ := fun (i : Fin m) (t : Fin i.val → Fin b) (z : Fin b) =>
    φ i (fun j => (phaseLeft a0 t j).val) z.val
  let F := fun x => starRingEnd ℂ (χ (L x : ZMod (b ^ k)))
  let G := fun _ : Fin m → Fin b => ψ top.val
  refine ⟨c * v * v, Φ, F, G, ?_,
    fun i t z => (hφ i (fun j => (phaseLeft a0 t j).val) z.val).le,
    ?_, fun _ => (hψ top.val).le, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    exact fun h => hc hχ (Int.natCast_dvd.mpr
      (hvc.symm.dvd_of_dvd_mul_right (hvc.symm.dvd_of_dvd_mul_right h)))
  · intro x
    dsimp only [F]
    rw [Complex.norm_conj]
    exact χ.norm_le_one _
  intro x y
  have hL : (L x).natAbs.Coprime (b ^ (m + 1)) := by
    apply Nat.Coprime.pow_right
    rw [← phase_isUnit]
    have hmod : (L x : ZMod b) = (((a0.val : ℤ) + H : ℤ) : ZMod b) := by
      dsimp only [L]
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [hmod, phase_isUnit]
    exact hH
  obtain ⟨u, hu⟩ := phase_inv hL
  have he := hstep (fun j => (phaseLeft a0 x j).val) (fun j => (phaseRight top y j).val)
    rfl (fun j => (phaseLeft a0 x j).isLt) (fun j => (phaseRight top y j).isLt)
  rw [phase_left_val, phase_right_val] at he
  have hpack : ((pack a0 top mid x y : ℕ) : ℤ) + h0 =
      L x + ((b ^ (m + 1 + r) : ℕ) : ℤ) * Y y := by
    dsimp only [pack, L, H, Y]
    push_cast
    ring
  rw [hpack, hlin (L x) u (Y y) hu, map_mul, phase_conj, he u hu, phase_last, ← mul_assoc]
  simp only [kernel, phase_rev, phase_succ, phase_pre]
  rfl

end S6

namespace S6
open Finset

lemma warLarge (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b)) (d1 d2 : Fin b)
    (h1 : d1 ∈ A) (h2 : d2 ∈ A)
    (hd : Nat.Coprime ((d1.val:ℤ)-d2.val).natAbs b)
    (ha : ∀ a0 ∈ A0, Nat.Coprime a0.val b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (k : ℕ), 4 ≤ k →
      ∀ χ : DirichletCharacter ℂ (b^k), ¬ DirichletCharacter.FactorsThrough χ (b^(k-1)) →
      ‖∑ x ∈ WE b hb A A0 k, χ (x : ZMod (b^k))‖ ≤
        ρ ^ (k/2-1) * ((WE b hb A A0 k).card:ℝ) := by
  classical
  obtain ⟨ρ, hρ, hρ', hmaster⟩ := masterWar b hb A d1 d2 h1 h2 hd
  refine ⟨ρ, hρ, hρ', ?_⟩
  intro k hk χ hχ
  let m := k / 2 - 1
  let r := k % 2
  have hm : k/2 = m + 1 := by unfold m; omega
  have hr : k = m+1+r+(m+1) := by unfold r; omega
  let H := fun x : ℕ => starRingEnd ℂ (χ (x : ZMod (b ^ k)))
  let E := WE b hb A A0 k
  let low := fun x : ℕ => (⟨x % b, Nat.mod_lt _ (by omega)⟩ : Fin b)
  have hmap (x : ℕ) (hx : x ∈ E) : low x ∈ A0 := (mem_filter.mp hx).2.1
  have hfib (a0 : Fin b) (ha0 : a0 ∈ A0) (F : ℕ → ℂ) :
      (∑ x ∈ E.filter (fun x => low x = a0), F x) =
      ∑ top ∈ A, ∑ mid ∈ words A r, ∑ x ∈ words A m,
        ∑ y ∈ words A m, F (pack a0 top mid x y) := by
    refine Eq.trans ?_ (S6.split b k m r hb hk hr A a0 F)
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [E, WE, mem_filter]
    by_cases he : low x = a0
    · have he' : x % b = a0.val := congrArg Fin.val he
      have hm0 : low x ∈ A0 := he ▸ ha0
      simp only [he, he', low] at hm0 ⊢
      simp_all
    · have he' : x % b ≠ a0.val := fun hx => he (Fin.ext hx)
      simp only [he, he', false_and, and_false]
  have hsize : (E.card : ℝ) = ∑ a0 ∈ A0,
      ((E.filter (fun x => low x = a0)).card : ℝ) := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := low) (s := E) (t := A0) hmap]
  rw [← Complex.norm_conj, map_sum]
  change ‖∑ x ∈ E, H x‖ ≤ ρ ^ m * (E.card : ℝ)
  rw [← sum_fiberwise_of_maps_to hmap H, hsize, mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a0 ha0 => ?_
  have hunit : Nat.Coprime ((a0.val : ℤ) + 0).natAbs b := by simpa using ha a0 ha0
  have hp (top : Fin b) (mid : Fin r → Fin b) :
      ‖∑ x ∈ words A m, ∑ y ∈ words A m, H (pack a0 top mid x y)‖ ≤
        ρ^m * ((words A m).card : ℝ)^2 := by
    obtain ⟨v, φ, f, g, hv, hφ, hf, hg, hker⟩ :=
      phaseWar b k m r hb hk hm hr 0 a0 hunit χ hχ top mid
    simp only [add_zero, Int.cast_natCast] at hker
    simp only [H, hker]
    exact hmaster m v hv φ f g hφ hf hg
  have hE : ((E.filter (fun x => low x = a0)).card : ℝ) =
      A.card * ((words A r).card:ℝ) * ((words A m).card:ℝ)^2 := by
    have hcount := hfib a0 ha0 (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hcount
    apply Complex.ofReal_inj.mp
    push_cast
    rw [hcount]
    ring
  rw [hfib a0 ha0 H, hE]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun top _ => (norm_sum_le _ _).trans
    (sum_le_sum fun mid _ => hp top mid)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul]
  ring

end S6

namespace S6

open Finset
open scoped Classical

private lemma war_level_card {b k t : ℕ} (hb : 2 ≤ b) (ht : t ≤ k)
    (S : Finset (DirichletCharacter ℂ (b^k)))
    (hf : ∀ χ ∈ S, χ.FactorsThrough (b^t)) : S.card ≤ b^t := by
  have : NeZero (b^t) := ⟨by positivity⟩
  let g := DirichletCharacter.changeLevel (R := ℂ) (pow_dvd_pow b ht)
  have hsub : S ⊆ univ.image g := by
    intro χ hχ
    obtain ⟨hd, χ₀, he⟩ := hf χ hχ
    exact mem_image.mpr ⟨χ₀, mem_univ _, he.symm⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le _

private lemma war_geom {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) (k : ℕ) :
    (∑ t ∈ Ico 1 (k + 1), x^t) ≤ 1 / 2 := by
  refine (geom_sum_Ico_le_of_lt_one hx (by linarith : x < 1)).trans ?_
  rw [pow_one]
  exact (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr (by linarith)

lemma warSpectral (b k s : ℕ) [NeZero (b^k)] (hb : 2 ≤ b) (_hk : 1 ≤ k) (E : Finset ℕ)
    (ρ : ℝ) (hr : 0 < ρ) (hr' : (b : ℝ) * ρ^s ≤ 1 / 3)
    (bound : ∀ χ : DirichletCharacter ℂ (b^k), χ ≠ 1 →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ χ.FactorsThrough (b^t) ∧
        ‖∑ x ∈ E, χ (x : ZMod (b^k))‖ ≤ ρ ^ t * (E.card : ℝ)) :
    (∑ χ : DirichletCharacter ℂ (b^k) with χ ≠ 1,
      ‖∑ x ∈ E, χ (x : ZMod (b^k))‖ ^ s) ≤ (1 / 2 : ℝ) * (E.card : ℝ)^s := by
  choose! level hlevel using bound
  let S := (univ : Finset (DirichletCharacter ℂ (b^k))).filter (fun χ => χ ≠ 1)
  have hm : ∀ χ ∈ S, level χ ∈ Ico 1 (k + 1) := by
    intro χ hχ
    obtain ⟨ht, ht', _⟩ := hlevel χ (mem_filter.mp hχ).2
    exact mem_Ico.mpr ⟨ht, Nat.lt_succ_of_le ht'⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (war_geom (by positivity) hr' k) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  let T := S.filter (fun χ => level χ = t)
  have hT (χ : DirichletCharacter ℂ (b^k)) (hχ : χ ∈ T) :
      χ.FactorsThrough (b^t) ∧
        ‖∑ x ∈ E, χ (x : ZMod (b^k))‖ ≤ ρ ^ t * (E.card : ℝ) := by
    obtain ⟨hS, he⟩ := mem_filter.mp hχ
    rw [← he]
    exact (hlevel χ (mem_filter.mp hS).2).2.2
  have hcard : (T.card : ℝ) ≤ (b : ℝ)^t := by
    exact_mod_cast war_level_card hb (Nat.le_of_lt_succ (mem_Ico.mp ht).2)
      T (fun χ hχ => (hT χ hχ).1)
  calc
    _ ≤ ∑ _χ ∈ T, (ρ ^ t * (E.card : ℝ))^s :=
      sum_le_sum fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hT χ hχ).2 s
    _ ≤ (b : ℝ)^t * (ρ ^ t * (E.card : ℝ))^s := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s t, mul_assoc]

end S6

namespace S6

lemma warPower (b : ℕ) (hb : 2 ≤ b) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d t : ℕ), 0 < d → d ≤ b^t → ρ ^ t ≤ (d:ℝ)^(-η) := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlog := Real.log_pos hb'
  have hneg := Real.log_neg hρ hρ'
  let η := -Real.log ρ / Real.log b
  have hη : 0 < η := div_pos (neg_pos.mpr hneg) hlog
  refine ⟨η, hη, ?_⟩
  intro d t hd hdt
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdt' : (d:ℝ) ≤ (b:ℝ)^t := by exact_mod_cast hdt
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hd']
  calc
    _ = -η * Real.log ((b:ℝ)^t) := by
      rw [Real.log_pow]
      unfold η
      field_simp
    _ ≤ _ := mul_le_mul_of_nonpos_left (Real.log_le_log hd' hdt') (neg_nonpos.mpr hη.le)

lemma warScale (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ t : ℕ, 4 ≤ t → ρ^(t/2-1) ≤ R^t := by
  have hneg := Real.log_neg hρ hρ'
  refine ⟨Real.exp (Real.log ρ / 5), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro t ht
  have hle : (t : ℝ) ≤ 5 * ((t/2-1 : ℕ) : ℝ) := by
    exact_mod_cast (show t ≤ 5 * (t/2-1) by omega)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_exp]
  linarith only [mul_le_mul_of_nonpos_left hle hneg.le]

end S6

namespace S6

open Finset
open scoped Classical

private lemma war_power (N s : ℕ) (E : Finset ℕ) (χ : DirichletCharacter ℂ N) :
    (∑ x ∈ E, χ (x : ZMod N)) ^ s =
      ∑ tup : Fin s → {x // x ∈ E}, χ (∏ i : Fin s, ((tup i).1 : ZMod N)) := by
  calc
    _ = ∏ _i : Fin s, ∑ x : {x // x ∈ E}, χ (x.val : ZMod N) := by
      rw [prod_const, card_univ, Fintype.card_fin,
        sum_subtype E (p := fun x => x ∈ E) (fun _ => Iff.rfl)]
    _ = _ := by
      rw [Fintype.prod_sum (κ := fun _ : Fin s => {x // x ∈ E})
        (fun _ x => χ (x.val : ZMod N))]
      simp only [map_prod]

private lemma war_orth (N s : ℕ) [NeZero N] (E : Finset ℕ) (c : ZMod N) (hc : IsUnit c) :
    (∑ χ : DirichletCharacter ℂ N, χ c⁻¹ * (∑ x ∈ E, χ (x : ZMod N)) ^ s) =
      ((univ.filter (fun tup : Fin s → {x // x ∈ E} =>
        (∏ i : Fin s, ((tup i).1 : ZMod N)) = c)).card : ℂ) * (Nat.totient N : ℂ) := by
  simp_rw [war_power, mul_sum]
  rw [sum_comm]
  simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc, eq_comm (a := c)]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma warFourier (N s : ℕ) [NeZero N] (_hs : 1 ≤ s) (E : Finset ℕ)
    (hE : ∀ x ∈ E, IsUnit (x : ZMod N)) (c : ZMod N) (hc : IsUnit c)
    (hb : (∑ χ : DirichletCharacter ℂ N with χ ≠ 1,
      ‖∑ x ∈ E, χ (x : ZMod N)‖ ^ s) ≤ (1 / 2 : ℝ) * (E.card : ℝ)^s) :
    let count := (Finset.univ.filter (fun tup : Fin s → {x // x ∈ E} =>
      (∏ i : Fin s, ((tup i).1 : ZMod N)) = c)).card
    |(count : ℝ) - ((E.card : ℝ) ^ s / (Nat.totient N : ℝ))| ≤
      (1 / 2) * ((E.card : ℝ) ^ s / (Nat.totient N : ℝ)) := by
  intro count
  let T := fun χ : DirichletCharacter ℂ N => χ c⁻¹ * (∑ x ∈ E, χ (x : ZMod N)) ^ s
  have h1 : T 1 = (E.card : ℂ)^s := by
    have hi : IsUnit c⁻¹ := isUnit_iff_exists_inv.mpr ⟨c, ZMod.inv_mul_of_unit c hc⟩
    have hs1 : (∑ x ∈ E, (1 : DirichletCharacter ℂ N) (x : ZMod N)) = (E.card : ℂ) := by
      calc
        _ = ∑ _x ∈ E, (1 : ℂ) := sum_congr rfl fun x hx => MulChar.one_apply (hE x hx)
        _ = _ := by simp
    dsimp only [T]
    rw [MulChar.one_apply hi, hs1, one_mul]
  have hs : (∑ χ : DirichletCharacter ℂ N with χ ≠ 1, T χ) =
      (count : ℂ) * (Nat.totient N : ℂ) - (E.card : ℂ)^s := by
    rw [filter_ne', sum_erase_eq_sub (mem_univ _), h1]
    exact congrArg (fun z : ℂ => z - (E.card : ℂ)^s) (war_orth N s E c hc)
  have herr : |(count : ℝ) * (Nat.totient N : ℝ) - (E.card : ℝ)^s| ≤
      (1 / 2 : ℝ) * (E.card : ℝ)^s := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rw [← hs]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hb)
    intro χ _
    dsimp only [T]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have ht : 0 < (Nat.totient N : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have heq : ((count : ℝ) * (Nat.totient N : ℝ) - (E.card : ℝ)^s) /
      (Nat.totient N : ℝ) = (count : ℝ) - (E.card : ℝ)^s / (Nat.totient N : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ ht.ne']
  rw [← heq, abs_div, abs_of_pos ht, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right herr ht.le

end S6

namespace S6

open Filter
open scoped Topology

lemma warFinite {ι : Type} [Finite ι] (p : ι → Prop) (f g : ι → ℝ)
    (h : ∀ i, p i → f i < g i) (_hg : ∀ i, 0 ≤ g i) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i, p i → f i ≤ R^3 * g i := by
  have hall : ∀ᶠ R : ℝ in 𝓝 (1 : ℝ), ∀ i, p i → f i ≤ R^3 * g i := by
    rw [eventually_all]
    intro i
    by_cases hi : p i
    · have hc : ContinuousAt (fun R : ℝ => R^3 * g i) 1 := by fun_prop
      have ht := hc.tendsto.eventually_const_lt
        (show f i < (1 : ℝ)^3 * g i by simpa using h i hi)
      exact ht.mono fun R hR _ => hR.le
    · exact Eventually.of_forall fun _ hp => (hi hp).elim
  have hpos : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ), 0 < R :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ), R < 1 := self_mem_nhdsWithin
  exact (hpos.and (hlt.and (hall.filter_mono nhdsWithin_le_nhds))).exists

end S6

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Vdp2CompositeConductorWaring : (∀ (b : ℕ) (hb : 2 ≤ b) (A A0 : Finset (Fin b)) (d1 d2 : Fin b), d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → A0.Nonempty → (∀ a0 ∈ A0, Nat.Coprime a0.1 b) → (∀ (χ : DirichletCharacter ℂ b), χ ≠ 1 → ∃ a1 ∈ A0, ∃ a2 ∈ A0, χ (a1.1 : ZMod b) ≠ χ (a2.1 : ZMod b)) → (∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)), χ ≠ 1 → let E := (Finset.range (b ^ k)).filter (fun x => ⟨x % b, Nat.mod_lt _ (by omega)⟩ ∈ A0 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A); ‖∑ x ∈ E, χ (x : ZMod (b ^ k))‖ ≤ C * ((DirichletCharacter.conductor χ : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧ (∃ (s0 : ℕ), 1 ≤ s0 ∧ ∀ (s : ℕ), s0 ≤ s → ∀ (k : ℕ) (hk : 1 ≤ k) (c : ZMod (b ^ k)), IsUnit c → let E := (Finset.range (b ^ k)).filter (fun x => ⟨x % b, Nat.mod_lt _ (by omega)⟩ ∈ A0 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A); let count := (Finset.univ.filter (fun tup : Fin s → {x // x ∈ E} => (∏ i : Fin s, ((tup i).1 : ZMod (b ^ k))) = c)).card; |(count : ℝ) - ((E.card : ℝ) ^ s / (Nat.totient (b ^ k) : ℝ))| ≤ (1 / 2) * ((E.card : ℝ) ^ s / (Nat.totient (b ^ k) : ℝ)))) := by
  classical
  intro b hb A A0 d1 d2 h1 h2 hd hne ha hsep
  have hnb : NeZero b := ⟨by omega⟩
  let E := S6.WE b hb A A0
  let Λ := fun (t : ℕ) (χ : DirichletCharacter ℂ (b^t)) =>
    ‖∑ x ∈ E t, χ (x : ZMod (b^t))‖
  obtain ⟨ρ,hρ,hρ',hlarge⟩ := S6.warLarge b hb A A0 d1 d2 h1 h2 hd ha
  obtain ⟨r,hr,hr',hs⟩ := S6.warScale ρ hρ hρ'
  let ι := (t : Fin 4) × DirichletCharacter ℂ (b^t.val)
  let P : ι → Prop := fun z => 1 ≤ z.1.val ∧ ¬ z.2.FactorsThrough (b^(z.1.val-1))
  let f : ι → ℝ := fun z => Λ z.1.val z.2
  let g : ι → ℝ := fun z => ((E z.1.val).card:ℝ)
  have hsmall : ∀ z, P z → f z < g z := by
    intro z hz
    exact S6.warStrict b hb A A0 d1 d2 h1 h2 hd hne ha hsep z.1.val hz.1 z.2 hz.2
  obtain ⟨u,hu,hu',hus⟩ := S6.warFinite P f g hsmall (fun z => Nat.cast_nonneg _)
  let R := max r u
  have hR : 0 < R := hr.trans_le (le_max_left _ _)
  have hR' : R < 1 := max_lt hr' hu'
  have hmin (t : ℕ) (ht : 1 ≤ t) (χ : DirichletCharacter ℂ (b^t))
      (hχ : ¬ χ.FactorsThrough (b^(t-1))) : Λ t χ ≤ R^t * ((E t).card:ℝ) := by
    by_cases h4 : 4 ≤ t
    · exact (hlarge t h4 χ hχ).trans (mul_le_mul_of_nonneg_right
        ((hs t h4).trans (pow_le_pow_left₀ hr.le (le_max_left r u) _)) (Nat.cast_nonneg _))
    · have h3 : t ≤ 3 := by omega
      have hx := hus ⟨⟨t,by omega⟩,χ⟩ ⟨ht,hχ⟩
      exact hx.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hu.le hu'.le h3).trans
          (pow_le_pow_left₀ hu.le (le_max_right r u) t)) (Nat.cast_nonneg _))
  have hbound (k : ℕ) (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (b^k)) (hχ : χ ≠ 1) :
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ χ.FactorsThrough (b^t) ∧
        Λ k χ ≤ R^t * ((E k).card:ℝ) ∧ χ.conductor ≤ b^t ∧ 0 < χ.conductor := by
    obtain ⟨t,ht,htk,ψ,hψ,he,hft,hc,hcp⟩ := S6.warHeight b k hb hk χ hχ
    refine ⟨t,ht,htk,hft,?_,hc,hcp⟩
    rw [he]
    exact S6.warReduce b hb A A0 ha k t ht htk ψ (R^t) (hmin t ht ψ hψ)
  constructor
  · obtain ⟨η,hη,hdec⟩ := S6.warPower b hb R hR hR'
    refine ⟨1,η,one_pos,hη,?_⟩
    intro k hk χ hχ S
    obtain ⟨t,_,_,_,hx,hc,hcp⟩ := hbound k hk χ hχ
    rw [one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_right (hdec χ.conductor t hcp hc) (Nat.cast_nonneg _))
  · have hlim : Filter.Tendsto (fun s : ℕ => (b:ℝ) * R^s) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR').const_mul (b:ℝ)
    obtain ⟨s0,h0⟩ := Filter.eventually_atTop.1 (hlim.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)))
    refine ⟨max s0 1,le_max_right _ _,?_⟩
    intro s hs' k hk c hc T count
    refine S6.warFourier (b^k) s ((le_max_right s0 1).trans hs') (E k)
      (S6.warUnit b hb A A0 ha k hk) c hc ?_
    refine S6.warSpectral b k s hb hk (E k) R hR
      (h0 s ((le_max_left _ _).trans hs')).le ?_
    intro χ hχ
    obtain ⟨t,ht,htk,hft,hx,_,_⟩ := hbound k hk χ hχ
    exact ⟨t,ht,htk,hft,hx⟩
