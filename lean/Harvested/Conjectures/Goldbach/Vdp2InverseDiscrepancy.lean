import Conjectures.Goldbach.Vdp2InverseSmallFrequencies
import Conjectures.Goldbach.Vdp2KloostermanAndWeylCor
import Mathlib
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality

private theorem transferET : ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset ℕ) (H : ℕ),
    1 ≤ E.card → 1 ≤ H → ∀ (θ : ℕ → ℝ), (∀ x, 0 ≤ θ x ∧ θ x < 1) →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    |(((E.filter (fun x => θ x < u)).card : ℝ) / (E.card : ℝ)) - u| ≤
    C * (1/((H:ℝ)+1) + ∑ h ∈ Finset.Icc 1 H, (1/(h:ℝ)) *
      (‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) * (θ x : ℂ)))‖ /
        (E.card:ℝ))) := by
  classical
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  refine ⟨C,hC,?_⟩
  intro E H hE hH θ hθ u hu hu1
  let e : Fin E.card ≃ ↥E := (Finset.equivFin E).symm
  have reindex {R : Type} [AddCommMonoid R] (f : ℕ → R) :
      (∑ i : Fin E.card, f (e i).val) = ∑ x ∈ E, f x := by
    calc
      _ = ∑ y : ↥E, f y.val := e.sum_comp (fun y => f y.val)
      _ = _ := Finset.sum_attach E f
  have cnt (d : DecidablePred (fun i : Fin E.card =>
      0 ≤ Int.fract (θ (e i).val) ∧ Int.fract (θ (e i).val) < u)) :
      (@Finset.filter _ (fun i : Fin E.card =>
      0 ≤ Int.fract (θ (e i).val) ∧ Int.fract (θ (e i).val) < u) d Finset.univ).card =
      (E.filter (fun x => θ x < u)).card := by
    rw [Subsingleton.elim d (inferInstance : DecidablePred (fun i : Fin E.card =>
      0 ≤ Int.fract (θ (e i).val) ∧ Int.fract (θ (e i).val) < u))]
    have fr (n : ℕ) : Int.fract (θ n) = θ n :=
      Int.fract_eq_self.mpr (hθ n)
    have pos (n : ℕ) := (hθ n).1
    simp only [fr, pos, true_and]
    simpa [← Finset.sum_filter] using reindex (fun n => if θ n < u then (1:ℕ) else 0)
  have sums (h : ℕ) :
      (∑ i : Fin E.card, Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * θ (e i).val))) =
      ∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) * (θ x : ℂ))) := by
    push_cast
    exact reindex (fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((h : ℂ) * (θ x : ℂ))))
  have ht := h E.card H hE hH (fun i => θ (e i).val) 0 u le_rfl hu hu1
  simpa only [cnt, sub_zero, sums, norm_div, Complex.norm_natCast] using ht




private theorem chooseScale (b k : ℕ) (hb : 3 ≤ b) (η : ℝ) (hη : 0 < η) :
    let δ := min (η/2) (1/8)
    let X := ((b^k:ℕ):ℝ)
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ b^(k/8) ∧ 1/((H:ℝ)+1) ≤ b * X^(-δ) ∧
      (H:ℝ) * X^(-η) ≤ X^(-δ) := by
  intro δ X
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have x1 : 1 ≤ X := by
    unfold X
    rw [Nat.cast_pow]
    exact one_le_pow₀ b1
  have xp : 0 < X := by linarith
  have dp : 0 ≤ δ := by unfold δ; positivity
  have d8 : δ ≤ 1/8 := min_le_right _ _
  have de : δ ≤ η/2 := min_le_left _ _
  have cap : X^δ ≤ (b:ℝ)^(k/8+1) := by
    have hle : (X^δ)^8 ≤ ((b:ℝ)^(k/8+1))^8 := by
      rw [← Real.rpow_mul_natCast xp.le, ← pow_mul]
      calc
        _ ≤ X^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num; linarith)
        _ = (b:ℝ)^k := by simp [X]
        _ ≤ _ := pow_le_pow_right₀ b1 (by omega)
    exact le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ) ≠ 0) (by positivity) hle
  let H := min ⌊X^δ⌋₊ (b^(k/8))
  have lo : 1 ≤ H := le_min
    (Nat.le_floor (by simpa using Real.one_le_rpow x1 dp))
    (one_le_pow₀ (by omega))
  refine ⟨H, lo, min_le_right _ _, ?_, ?_⟩
  · have bd : X^δ ≤ (b:ℝ)*((H:ℝ)+1) := by
      unfold H
      rcases le_total ⌊X^δ⌋₊ (b^(k/8)) with h|h
      · rw [min_eq_left h]
        exact (Nat.lt_floor_add_one _).le.trans (le_mul_of_one_le_left (by positivity) b1)
      · rw [min_eq_right h, Nat.cast_pow]
        rw [pow_succ'] at cap
        exact cap.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [Real.rpow_neg xp.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using bd
  · have hH : (H:ℝ) ≤ X^δ :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    calc
      _ ≤ X^δ * X^(-η) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add xp]
        exact Real.rpow_le_rpow_of_exponent_le x1 (by linarith)

open Shifted


set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Vdp2InverseDiscrepancy : (∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d₁ d₂ : Fin b), d₁ ∈ A → d₂ ∈ A →
  Nat.Coprime ((d₁.val : ℤ) - d₂.val).natAbs b →
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 4 ≤ k → ∀ a₀ : Fin b, Nat.Coprime a₀.val b →
  let E := (Finset.range (b^k)).filter (fun x => x % b = a₀.val ∧
    ∀ j : Fin (k-1), (⟨(x / b^(j.val+1)) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ∈ A)
  let θ := fun x : ℕ => (ZMod.val ((x : ZMod (b^k))⁻¹) : ℝ) / ((b^k : ℕ) : ℝ)
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    |(((E.filter (fun x => θ x < u)).card : ℝ) / (E.card : ℝ)) - u| ≤
      C * ((b^k : ℕ) : ℝ)^(-η)) := by
  intro b hb A d₁ d₂ hd₁ hd₂ hd
  obtain ⟨C,η,hC,hη,hs⟩ := Conjectures.Goldbach.Vdp2InverseSmallFrequencies b hb A d₁ d₂ hd₁ hd₂ hd
  obtain ⟨D,hD,het⟩ := transferET
  let δ := min (η/2) (1/8)
  have hp : 0 < b := by omega
  refine ⟨D*((b:ℝ)+C),δ,by positivity,by unfold δ; positivity,?_⟩
  intro k hk a₀ ha E θ u hu hu'
  let X : ℝ := ((b^k:ℕ):ℝ)
  obtain ⟨H,hH,hH',hscale,hscale'⟩ := chooseScale b k hb η hη
  have hE : 0 < E.card := by
    change 0 < (fixedE hb A k a₀).card
    rw [card_fixedE hb A k (by omega)]
    exact pow_pos (Finset.card_pos.mpr ⟨d₁,hd₁⟩) _
  have hN : 0 < (E.card:ℝ) := Nat.cast_pos.mpr hE
  have hθ (x : ℕ) : 0 ≤ θ x ∧ θ x < 1 := by
    haveI : NeZero (b^k) := ⟨by positivity⟩
    unfold θ
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    exact_mod_cast ZMod.val_lt ((x:ZMod (b^k))⁻¹)
  refine (het E H hE hH θ hθ u hu hu').trans ?_
  rw [mul_assoc D, add_mul]
  apply mul_le_mul_of_nonneg_left _ hD.le
  refine add_le_add hscale ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 H, C * X^(-η) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
      have h₁ : 1 / (i:ℝ) ≤ 1 := (div_le_self (by norm_num) (by exact_mod_cast hi₁))
      refine (mul_le_of_le_one_left ?_ h₁).trans ?_
      · positivity
      · exact (div_le_iff₀ hN).mpr (hs k hk a₀ ha i hi₁ (hi₂.trans hH'))
    _ = C * ((H:ℝ) * X^(-η)) := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,show H+1-1=H by omega]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale' hC.le