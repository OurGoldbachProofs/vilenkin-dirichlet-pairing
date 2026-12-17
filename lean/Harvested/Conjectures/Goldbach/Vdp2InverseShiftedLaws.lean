import Mathlib
import Conjectures.Goldbach.Vdp2KloostermanAndWeylCor

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Vdp2InverseShiftedLaws : (∀ (b k h ν : ℕ), 3 ≤ b → 4 ≤ k → 1 ≤ h → h ≤ b^(k/8) →
  b^ν ∣ 2*h → ¬ b^(ν+1) ∣ 2*h →
  let L := ν+1
  let I := fun x : ℕ => (ZMod.val ((x : ZMod (b^k))⁻¹) : ℤ)
  let F := fun x : ℕ => (h : ℤ) * I x
  let Ψ := fun x : ℕ => -(h : ℤ) * I x ^ 2
  ∀ r : ℕ, r < b^L → Nat.Coprime r b →
  ∃ v : ℤ, (¬ (b : ℤ) ∣ v) ∧
    (∀ x y : ℕ, x % b^L = r →
      ((b^k : ℕ) : ℤ) ∣ F (x+b^(k-k/2)*y) - F x - ((b^(k-k/2) : ℕ) : ℤ)*Ψ x*y) ∧
    (∀ s : ℕ, L ≤ s → s+ν+1 ≤ k → ∀ x y : ℕ, x % b^L = r →
      ((b^(s+ν+1) : ℕ) : ℤ) ∣ Ψ (x+b^s*y) - Ψ x - ((b^(s+ν) : ℕ) : ℤ)*v*y)) := by
  intro b k h ν hb hk _ _ hd hn L I F Ψ r _ hr
  have : NeZero b := ⟨by omega⟩
  obtain ⟨q,hq⟩ := hd
  have inv (m x : ℕ) (hm : m ≤ k) (hx : x % b = r % b) :
      (x : ZMod (b^m)) * (I x : ZMod (b^m)) = 1 := by
    have hc : Nat.Coprime x b := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hx,
        ← Nat.gcd_rec, Nat.gcd_comm]
      exact hr
    have he : (x : ZMod (b^k)) * (I x : ZMod (b^k)) = 1 := by
      simp only [I, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one x (hc.pow_right k)
    have e := congrArg (ZMod.castHom (pow_dvd_pow b hm) (ZMod (b^m))) he
    simpa only [map_mul, map_natCast, map_intCast, map_one] using e
  have red (x : ℕ) (hx : x % b^L = r) : x % b = r % b := by
    rw [← hx, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by unfold L; omega))]
  have base (x : ℕ) (hx : x % b = r % b) : (r : ZMod b) * (I x : ZMod b) = 1 := by
    have he := inv 1 x (by omega) hx
    rw [pow_one] at he
    rwa [show (r : ZMod b) = x from (ZMod.natCast_eq_natCast_iff ..).mpr hx.symm]
  have lin (m s x y : ℕ) (hm : m ≤ k) (hs : 1 ≤ s) (ht : m ≤ s+s)
      (hx : x % b = r % b) :
      (I (x+b^s*y) : ZMod (b^m)) = (I x : ZMod (b^m)) - (b : ZMod (b^m))^s*y*(I x : ZMod (b^m))^2 := by
    have hz : (x+b^s*y) % b = r % b := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self b (by omega)) y), add_zero, Nat.mod_mod, hx]
    have e := inv m (x+b^s*y) hm hz
    push_cast at e
    have a := inv m x hm hx
    have z : (b : ZMod (b^m))^s * b^s = 0 := by
      rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow b ht
    have c : ((x : ZMod (b^m))+b^s*y) * ((I x : ZMod (b^m))-b^s*y*(I x : ZMod (b^m))^2) = 1 := by
      linear_combination (1 - (b : ZMod (b^m))^s*y*(I x : ZMod (b^m))) * a - (y : ZMod (b^m))^2*(I x : ZMod (b^m))^2 * z
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact e) c
  refine ⟨(q : ℤ)*I r^3, ?_, ?_, ?_⟩
  · intro d
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at e
    have a := base r rfl
    have a3 := congrArg (fun t : ZMod b => t^3) a
    have f : (q : ZMod b) = 0 := by
      linear_combination (r : ZMod b)^3 * e - (q : ZMod b) * a3
    apply hn
    rw [hq, pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff ..).mp f)
  · intro x y hx
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [F, Ψ]
    push_cast
    rw [lin k (k-k/2) x y le_rfl (by omega) (by omega) (red x hx)]
    ring
  · intro s hs hm x y hx
    unfold L at hs
    have ex : (I x : ZMod b) = (I r : ZMod b) :=
      left_inv_eq_right_inv (by rw [mul_comm]; exact base x (red x hx)) (base r rfl)
    have d : (b : ℤ) ∣ I x^3 - I r^3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ex, sub_self]
    have dv := mul_dvd_mul (dvd_refl ((b : ℤ)^(s+ν))) d
    rw [← pow_succ, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at dv
    push_cast at dv
    let A := ZMod (b^(s+ν+1))
    have z : (b : A)^s * b^s = 0 := by
      rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow b (by omega)
    have eq : 2*(h : A) = (b : A)^ν*q := by simpa using congrArg (fun t : ℕ => (t : A)) hq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [Ψ]
    push_cast
    rw [lin _ s x y hm (by omega) (by omega) (red x hx)]
    linear_combination (b : A)^s*y*(I x : A)^3 * eq + (q : A)*y * dv - (h : A)*y^2*(I x : A)^4 * z
