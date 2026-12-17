import Mathlib

namespace MidVDP

open Complex

lemma phase (N T K : ℕ) (hN : 0 < N) (hT : N ∣ T) (hK : K = T * N)
    (χ : DirichletCharacter ℂ K) :
    ∃ c : ℤ, ∀ z : ℤ, χ (1 + (T : ZMod K) * (z : ZMod K)) =
      exp (2 * (Real.pi : ℂ) * I * ((c : ℂ) * z / N)) := by
  let f := fun z : ℤ => χ (1 + (T : ZMod K) * (z : ZMod K))
  have hzero : f 0 = 1 := by simp [f]
  have hmul : (T : ZMod K) * N = 0 := by
    rw [← Nat.cast_mul, ← hK, ZMod.natCast_self]
  have hsq : (T : ZMod K) * T = 0 := by
    obtain ⟨a, ha⟩ := hT
    nth_rw 2 [ha]
    rw [Nat.cast_mul, ← mul_assoc, hmul, zero_mul]
  have hadd (x y : ℤ) : f (x+y) = f x * f y := by
    unfold f
    rw [← map_mul, Int.cast_add]
    congr 1
    linear_combination - (x : ZMod K) * (y : ZMod K) * hsq
  have hnz : f 1 ≠ 0 := by
    have hh := hadd 1 (-1)
    rw [show (1 : ℤ) + -1 = 0 by decide, hzero] at hh
    exact left_ne_zero_of_mul (hh.symm.trans_ne one_ne_zero)
  let w := log (f 1)
  have hw : exp w = f 1 := exp_log hnz
  have hall (z : ℤ) : f z = exp ((z : ℂ) * w) := by
    induction z using Int.induction_on with
    | zero => simp [hzero]
    | succ i ih => rw [hadd, ih, Int.cast_add, Int.cast_one, add_mul, one_mul, exp_add, hw]
    | pred i ih =>
      apply mul_right_cancel₀ hnz
      rw [← hadd, sub_add_cancel, ih, ← hw, ← exp_add, Int.cast_sub, Int.cast_one]
      congr 1
      ring
  have he : exp ((N : ℂ) * w) = 1 := by
    simpa [f, hmul] using (hall (N : ℤ)).symm
  obtain ⟨c, hc⟩ := exp_eq_one_iff.mp he
  refine ⟨c, fun z => (hall z).trans ?_⟩
  congr 1
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  linear_combination (z : ℂ) * hc

lemma prim (N T K : ℕ) (hK : K = T * N) (hk : 0 < K)
    (χ : DirichletCharacter ℂ K) (c : ℤ)
    (hf : ∀ z : ℤ, χ (1 + (T : ZMod K) * (z : ZMod K)) =
      exp (2 * (Real.pi : ℂ) * I * ((c : ℂ) * z / N)))
    (hp : χ.IsPrimitive) : c.natAbs.Coprime N := by
  have : NeZero K := ⟨hk.ne'⟩
  apply Nat.coprime_of_dvd
  intro p hpr hpc hpn
  obtain ⟨m, hm⟩ := hpn
  have hd : K = T * m * p := by rw [hK, hm]; ring
  have hdv : T * m ∣ K := ⟨p, hd⟩
  have hlt : T * m < K := by
    have hpos : 0 < T*m := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at hd; omega)
    exact (lt_mul_of_one_lt_right hpos hpr.one_lt).trans_eq hd.symm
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
    have hc : (p : ℤ) ∣ c := Int.natAbs_dvd_natAbs.mp (by simpa using hpc)
    obtain ⟨v,hv⟩ := hc
    refine exp_eq_one_iff.mpr ⟨v*u, ?_⟩
    have hn : N ≠ 0 := by intro e; rw [e, mul_zero] at hK; omega
    have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    rw [hv, hm]
    push_cast
    ring
  have he : χ.conductor ≤ T*m := Nat.sInf_le hfct
  exact (he.trans_lt hlt).ne hp

end MidVDP

theorem Conjectures.Goldbach.VdpMidpointLinearization : (∀ (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (b ^ k)), let n := k / 2; let t := k - n; ∃ c : ℤ, (DirichletCharacter.IsPrimitive χ → Nat.Coprime c.natAbs b) ∧ ∀ (a u y : ℤ), (a : ZMod (b ^ n)) * (u : ZMod (b ^ n)) = 1 → χ ((a + ((b ^ t : ℕ) : ℤ) * y : ℤ) : ZMod (b ^ k)) = χ (a : ZMod (b ^ k)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * u * y : ℤ) : ℂ) / ((b ^ n : ℕ) : ℂ)))) := by
  intro b k hb hk χ n t
  have hn : 0 < n := by unfold n; omega
  have ht : n ≤ t := by unfold t n; omega
  have hK : b^k = b^t * b^n := by rw [← pow_add, show t+n=k by unfold t; omega]
  obtain ⟨c, hf⟩ := MidVDP.phase (b^n) (b^t) (b^k) (by positivity) (pow_dvd_pow b ht) hK χ
  refine ⟨c, fun hp => (MidVDP.prim _ _ _ hK (by positivity) χ c hf hp).of_dvd_right
    (dvd_pow_self b hn.ne'), ?_⟩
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
