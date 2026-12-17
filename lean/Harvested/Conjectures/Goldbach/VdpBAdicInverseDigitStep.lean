import Mathlib

namespace VdpInv

def part (b : ℕ) (h : ℤ) {k : ℕ} (a : Fin k → ℕ) : ℤ :=
  h + ∑ i, (a i : ℤ) * ((b ^ i.val : ℕ) : ℤ)

lemma trunc {n k : ℕ} (b : ℕ) (h : ℤ) (a : Fin n → ℕ) (hk : k ≤ n) :
    part b h a ≡ part b h (fun i : Fin k => a ⟨i.val, by omega⟩) [ZMOD ↑(b ^ k : ℕ)] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold part
  rw [Fin.sum_univ_add]
  apply Int.ModEq.add (Int.ModEq.refl _)
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  erw [add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (by
    simp only [Fin.val_natAdd, Nat.cast_pow]
    exact pow_dvd_pow _ (by omega)) _

lemma leading {n : ℕ} (b : ℕ) (h : ℤ) (a : Fin n → ℕ) (hn : 1 ≤ n)
    (v u : ℤ) (hv : (((a ⟨0, by omega⟩ : ℤ) + h : ℤ) : ZMod b) * (v : ZMod b) = 1)
    (hu : (part b h a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1) :
    u ≡ v [ZMOD (b : ℤ)] := by
  have ht := trunc b h a hn
  unfold part at ht
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, Nat.cast_one, mul_one, pow_one] at ht
  have huv := congrArg (ZMod.castHom (show b ∣ b^n from dvd_pow_self _ (by omega)) (ZMod b)) hu
  simp only [map_mul, map_intCast, map_one] at huv
  rw [← ZMod.intCast_eq_intCast_iff] at ht ⊢
  unfold part at huv
  rw [ht, add_comm] at huv
  calc
    _ = (u : ZMod b) * 1 := by ring
    _ = _ := by rw [← hv, ← mul_assoc, mul_comm (u : ZMod b), huv, one_mul]

noncomputable def inv (m : ℕ) (p : ℤ) : ℤ := ((p : ZMod m)⁻¹).val

lemma step {n k : ℕ} (b : ℕ) (hb : 2 ≤ b) (h : ℤ) (a : Fin n → ℕ)
    (hk : 1 ≤ k) (hkn : k < n) (v u : ℤ) (huv : u ≡ v [ZMOD (b : ℤ)])
    (hu : (part b h a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1) :
    let p := part b h (fun i : Fin k => a ⟨i.val, by omega⟩)
    u + v * v * (a ⟨k,hkn⟩ : ℤ) * (b^k : ℕ) ≡ inv (b^(k+1)) p [ZMOD ↑(b^(k+1) : ℕ)] := by
  intro p
  let d : ℤ := a ⟨k,hkn⟩
  let s : ℤ := (b^k : ℕ)
  let m := b^(k+1)
  have ht : part b h a ≡ p + d*s [ZMOD (m : ℤ)] := by
    have e := trunc b h a (show k+1 ≤ n by omega)
    unfold part at e
    rw [Fin.sum_univ_castSucc, ← add_assoc] at e
    exact e
  have hur : part b h a * u ≡ 1 [ZMOD ↑m] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one]
    have e := congrArg (ZMod.castHom (show m ∣ b^n from pow_dvd_pow _ hkn) (ZMod m)) hu
    simpa only [map_mul, map_one, map_intCast] using e
  have hd : (b : ℤ) ∣ (m : ℤ) := by exact_mod_cast dvd_pow_self b (Nat.succ_ne_zero k)
  have hp : part b h a ≡ p [ZMOD (b : ℤ)] :=
    (trunc b h a hkn.le).of_dvd (by exact_mod_cast dvd_pow_self b (by omega : k ≠ 0))
  have hpv : p * v ≡ 1 [ZMOD (b : ℤ)] :=
    (hp.mul huv).symm.trans (hur.of_dvd hd)
  have hl : p*v*v ≡ u [ZMOD (b : ℤ)] := by
    simpa only [one_mul] using (hpv.mul (Int.ModEq.refl v)).trans (by simpa using huv.symm : 1*v ≡ u [ZMOD (b : ℤ)])
  have hs : p*v*v*d*s ≡ u*d*s [ZMOD (m : ℤ)] := by
    have e := Int.ModEq.mul_right' (c := s) (hl.mul_right d)
    simpa only [m, pow_succ', Nat.cast_mul] using e
  have fin : p * (u + v*v*d*s) ≡ 1 [ZMOD (m : ℤ)] := by
    convert ((Int.ModEq.refl (p*u)).add hs).trans (Int.ModEq.trans _ hur) using 1
    · ring
    · convert (ht.mul_right u).symm using 1
      ring
  have : NeZero m := ⟨by unfold m; positivity⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one] at fin
  rw [← ZMod.intCast_eq_intCast_iff]
  change ((u + v*v*d*s : ℤ) : ZMod m) = (inv m p : ZMod m)
  unfold inv
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ fin).symm

noncomputable def e (m : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) / (m : ℂ)))

lemma norm_e (m : ℕ) (x : ℤ) : ‖e m x‖ = 1 := by
  unfold e
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (x / (m : ℝ))) using 3
  push_cast
  ring

lemma e_congr {m : ℕ} (hm : 0 < m) {x y : ℤ} (h : x ≡ y [ZMOD (m : ℤ)]) :
    e m x = e m y := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  rw [show y = x + m * t by omega]
  unfold e
  rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I t, ← Complex.exp_add]
  congr 1
  push_cast
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma e_scale (b : ℕ) (hb : 2 ≤ b) (x : ℤ) (k j n : ℕ) (hn : n = k+j) :
    e (b^n) (x * (b^j : ℕ)) = e (b^k) x := by
  rw [hn, pow_add]
  unfold e
  push_cast
  have : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  field_simp

lemma e_add (m : ℕ) (x y : ℤ) : e m (x+y) = e m x * e m y := by
  unfold e
  rw [Int.cast_add, add_div, mul_add, Complex.exp_add]

lemma expand (b n : ℕ) (c u : ℤ) (y : Fin n → ℕ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (((c * u * ∑ j : Fin n, ((y j : ℤ) * ((b ^ j.1 : ℕ) : ℤ)) : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ))) =
    ∏ j : Fin n, e (b^n) (-c*u*y j*(b^j.val : ℕ)) := by
  unfold e
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum]
  simp_rw [mul_assoc (-c * u), ← Finset.mul_sum]
  push_cast
  congr 1
  ring

lemma mirror (n : ℕ) (hn : 2 ≤ n) (f : Fin n → ℂ) :
    ∏ i, f i = f ⟨n-1, by omega⟩ * ∏ i : Fin (n-1), f ⟨n-2-i.val, by omega⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    refine (Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => f i.castSucc)).symm.trans ?_
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg f
    apply Fin.ext
    simp [Fin.revPerm, Fin.rev]
    <;> omega

lemma shift (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (u v d z c w : ℤ)
    (hw : u + v*v*d*(b^k : ℕ) ≡ w [ZMOD ↑(b^(k+1) : ℕ)]) :
    e (b^(k+1)) (-c*u*z) = e (b^(k+1)) (-c*w*z) * e b (c*v*v*d*z) := by
  rw [← e_congr (show 0 < b^(k+1) by positivity) ((hw.mul_left (-c)).mul_right z)]
  have hs := e_scale b hb (c*v*v*d*z) 1 k (k+1) (by omega)
  rw [pow_one] at hs
  rw [← hs, ← e_add]
  congr 1
  ring

end VdpInv

open VdpInv

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.VdpBAdicInverseDigitStep : (∀ (b n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) (c h0 : ℤ) (a0 : ℕ), a0 < b → Nat.Coprime ((a0 : ℤ) + h0).natAbs b → ∀ (v0 : ℤ), (((a0 : ℤ) + h0 : ℤ) : ZMod b) * (v0 : ZMod b) = 1 → ∃ (φ : ∀ i : Fin (n - 1), (Fin (i.1 + 1) → ℕ) → ℕ → ℂ) (φtop : ℕ → ℂ), (∀ i pre z, ‖φ i pre z‖ = 1) ∧ (∀ z, ‖φtop z‖ = 1) ∧ ∀ (a y : Fin n → ℕ), a ⟨0, by omega⟩ = a0 → (∀ i : Fin n, a i < b) → (∀ j : Fin n, y j < b) → let A : ℤ := h0 + ∑ i : Fin n, ((a i : ℤ) * ((b ^ i.1 : ℕ) : ℤ)); let Y : ℤ := ∑ j : Fin n, ((y j : ℤ) * ((b ^ j.1 : ℕ) : ℤ)); ∀ (u0 : ℤ), (A : ZMod (b ^ n)) * (u0 : ZMod (b ^ n)) = 1 → Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((c * u0 * Y : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ))) = φtop (y ⟨n - 1, by omega⟩) * ∏ i : Fin (n - 1), (φ i (fun t => a ⟨t.1, by have := t.2; have := i.2; omega⟩) (y ⟨n - 2 - i.1, by have := i.2; omega⟩) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((c * v0 * v0 * (a ⟨i.1 + 1, by have := i.2; omega⟩ : ℤ) * (y ⟨n - 2 - i.1, by have := i.2; omega⟩ : ℤ) : ℤ) : ℂ)) / (b : ℂ))))) := by
  intro b n hb hn c h a0 _ _ v hv
  refine ⟨fun i pre z => e (b^(i.val+1+1))
    (-c * inv (b^(i.val+1+1)) (part b h pre) * z),
    fun z => e b (-c*v*z), fun _ _ _ => norm_e _ _, fun _ => norm_e _ _, ?_⟩
  intro a y ha _ _ A Y u hu
  subst a0
  have huv := leading b h a (by omega) v u hv hu
  unfold Y
  rw [expand, mirror n hn]
  congr 1
  · rw [e_scale b hb _ 1 _ n (by simp; omega), pow_one]
    exact e_congr (by omega) ((huv.mul_left (-c)).mul_right _)
  · apply Finset.prod_congr rfl
    intro i _
    dsimp only
    rw [e_scale b hb _ (i.val+1+1) _ n (by omega)]
    exact shift b hb (i.val+1) u v _ _ c _ (step b hb h a (by omega) (by omega) v u huv hu)
