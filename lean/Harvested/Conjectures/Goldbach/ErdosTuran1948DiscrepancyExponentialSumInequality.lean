import Mathlib

private noncomputable def et_e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma et_e_zero : et_e 0 = 1 := by
  simp [et_e]

private lemma et_e_add (x y : ℝ) : et_e (x + y) = et_e x * et_e y := by
  simp only [et_e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma et_e_sub (x y : ℝ) : et_e (x - y) = et_e x * et_e (-y) := by
  rw [sub_eq_add_neg, et_e_add]

private lemma et_e_int (k : ℤ) : et_e (k : ℝ) = 1 := by
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [et_e, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma et_e_nat_mul (n : ℕ) (t : ℝ) : et_e ((n : ℝ) * t) = (et_e t) ^ n := by
  simp only [et_e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma et_e_conj (t : ℝ) : starRingEnd ℂ (et_e t) = et_e (-t) := by
  simp only [et_e, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma et_norm_e (t : ℝ) : ‖et_e t‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [et_e, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma et_e_periodic (h : ℤ) : Function.Periodic (fun t : ℝ => et_e ((h : ℝ) * t)) 1 := by
  intro t
  dsimp only
  have hrew : (h : ℝ) * (t + 1) = (h : ℝ) * t + (h : ℝ) := by ring
  rw [hrew, et_e_add, et_e_int, mul_one]

private lemma et_continuous_e_mul (c : ℝ) : Continuous (fun t : ℝ => et_e (c * t)) := by
  unfold et_e
  fun_prop

private lemma et_geom_range_mul (z : ℂ) (m : ℕ) :
    (z - 1) * (∑ k ∈ Finset.range m, z ^ k) = z ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma et_norm_e_sub_one_ge (t : ℝ) (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖et_e t - 1‖ := by
  have heq : et_e t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold et_e
    congr 1
    push_cast
    ring
  rw [heq]
  have hnormsq :
      Complex.normSq (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1) =
        (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul, mul_pow, sq_abs]
    have hcos : Real.cos (Real.pi * t) ^ 2 = 1 - Real.sin (Real.pi * t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    calc (2 * Real.cos (Real.pi * t) ^ 2 - 1 - 1) * (2 * Real.cos (Real.pi * t) ^ 2 - 1 - 1) +
          2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) *
            (2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))
        = 4 * (Real.cos (Real.pi * t) ^ 2 - 1) ^ 2 +
            4 * Real.sin (Real.pi * t) ^ 2 * Real.cos (Real.pi * t) ^ 2 := by ring
      _ = 2 ^ 2 * Real.sin (Real.pi * t) ^ 2 := by rw [hcos]; ring
  have hnorm :
      ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ =
        2 * |Real.sin (Real.pi * t)| := by
    rw [Complex.norm_def, hnormsq, Real.sqrt_sq (by positivity)]
  rw [hnorm]
  have hpit_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht]
  have hsin_lower : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) hpit_le
  have hsin_simp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_ne_zero]
  have hsin_abs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    have hle_pi : Real.pi * |t| ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at hsin_nn ⊢
      exact (abs_of_nonneg hsin_nn).symm
    · rw [abs_of_neg h] at hsin_nn ⊢
      have hneg : Real.sin (Real.pi * -t) = -Real.sin (Real.pi * t) := by
        rw [mul_neg, Real.sin_neg]
      rw [hneg] at hsin_nn ⊢
      exact (abs_of_nonpos (by linarith)).symm
  linarith

private lemma et_dirichlet_sum_bound (m : ℕ) (t : ℝ) (hpos : 0 < |t|) (ht : |t| ≤ 1 / 2) :
    ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ≤ 1 / (2 * |t|) := by
  have hsum_eq : (∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)) = ∑ k ∈ Finset.range m, (et_e t) ^ k :=
    Finset.sum_congr rfl fun k _ => et_e_nat_mul k t
  rw [hsum_eq]
  have hmul := et_geom_range_mul (et_e t) m
  have hnum : ‖(et_e t) ^ m - 1‖ ≤ 2 := by
    calc ‖(et_e t) ^ m - 1‖ ≤ ‖(et_e t) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖et_e t‖ ^ m + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [et_norm_e]; norm_num
  have hprod : ‖et_e t - 1‖ * ‖∑ k ∈ Finset.range m, (et_e t) ^ k‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hnum
  have hden : 4 * |t| ≤ ‖et_e t - 1‖ := et_norm_e_sub_one_ge t ht
  have hstep : 4 * |t| * ‖∑ k ∈ Finset.range m, (et_e t) ^ k‖ ≤ 2 := by
    calc 4 * |t| * ‖∑ k ∈ Finset.range m, (et_e t) ^ k‖
        ≤ ‖et_e t - 1‖ * ‖∑ k ∈ Finset.range m, (et_e t) ^ k‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ ≤ 2 := hprod
  rw [le_div_iff₀ (by positivity)]
  linarith

private noncomputable def et_K2 (m : ℕ) (t : ℝ) : ℝ :=
  (‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ^ 2) ^ 2

private lemma et_K2_nonneg (m : ℕ) (t : ℝ) : 0 ≤ et_K2 m t := by
  unfold et_K2
  positivity

private lemma et_K2_even (m : ℕ) (t : ℝ) : et_K2 m (-t) = et_K2 m t := by
  unfold et_K2
  have hconj :
      (∑ k ∈ Finset.range m, et_e ((k : ℝ) * (-t))) =
        starRingEnd ℂ (∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [et_e_conj, mul_neg]
  rw [hconj, Complex.norm_conj]

private lemma et_K2_periodic (m : ℕ) : Function.Periodic (et_K2 m) 1 := by
  intro t
  unfold et_K2
  have hsum :
      (∑ k ∈ Finset.range m, et_e ((k : ℝ) * (t + 1))) =
        ∑ k ∈ Finset.range m, et_e ((k : ℝ) * t) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrew : (k : ℝ) * (t + 1) = (k : ℝ) * t + ((k : ℤ) : ℝ) := by push_cast; ring
    rw [hrew, et_e_add, et_e_int, mul_one]
  rw [hsum]

private lemma et_K2_continuous (m : ℕ) : Continuous (et_K2 m) := by
  unfold et_K2
  have hsum : Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (et_continuous_e_mul (k : ℝ))
  exact ((hsum.norm).pow 2).pow 2

private lemma et_K2_le_pow_four (m : ℕ) (t : ℝ) : et_K2 m t ≤ (m : ℝ) ^ 4 := by
  unfold et_K2
  have h1 : ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ≤ (m : ℝ) := by
    calc ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Finset.range m, ‖et_e ((k : ℝ) * t)‖ := norm_sum_le _ _
      _ = (m : ℝ) := by simp [et_norm_e]
  have h2 : ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ^ 2 ≤ (m : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ k ∈ Finset.range m, et_e ((k : ℝ) * t))]
  nlinarith [sq_nonneg ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖, sq_nonneg (m : ℝ)]

private def et_quad (m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range m ×ˢ Finset.range m) ×ˢ (Finset.range m ×ˢ Finset.range m)

private def et_freq (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (p.1.1 : ℤ) - (p.1.2 : ℤ) + (p.2.1 : ℤ) - (p.2.2 : ℤ)

private def et_coeff (m : ℕ) (h : ℤ) : ℕ :=
  ((et_quad m).filter (fun p => et_freq p = h)).card

private lemma et_K2_fourier (m : ℕ) (_hm : 1 ≤ m) (t : ℝ) :
    ((et_K2 m t : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
        (et_coeff m h : ℂ) * et_e ((h : ℝ) * t) := by
  set z : ℂ := ∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)
  have hzsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hK2 : ((et_K2 m t : ℝ) : ℂ) = (z * starRingEnd ℂ z) * (z * starRingEnd ℂ z) := by
    unfold et_K2
    rw [sq, Complex.ofReal_mul, hzsq]
  have hconj : starRingEnd ℂ z = ∑ l ∈ Finset.range m, et_e (-((l : ℝ) * t)) := by
    simp only [z, map_sum]
    refine Finset.sum_congr rfl fun l _ => et_e_conj _
  have hpair :
      z * starRingEnd ℂ z =
        ∑ q ∈ Finset.range m ×ˢ Finset.range m, et_e ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * t) := by
    rw [hconj, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← et_e_add]
    congr 1
    push_cast
    ring
  have hquad :
      ((et_K2 m t : ℝ) : ℂ) = ∑ p ∈ et_quad m, et_e ((et_freq p : ℝ) * t) := by
    rw [hK2, hpair, Finset.sum_mul_sum, ← Finset.sum_product']
    unfold et_quad et_freq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← et_e_add]
    congr 1
    push_cast
    ring
  rw [hquad]
  have hmaps : ∀ p ∈ et_quad m, et_freq p ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2) := by
    intro p hp
    unfold et_quad at hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    unfold et_freq
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hconst :
      (∑ p ∈ (et_quad m).filter (fun p => et_freq p = h), et_e ((et_freq p : ℝ) * t)) =
        ∑ _p ∈ (et_quad m).filter (fun p => et_freq p = h), et_e ((h : ℝ) * t) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma et_integral_e_unit (h : ℤ) :
    (∫ t in (0 : ℝ)..(1 : ℝ), et_e ((h : ℝ) * t)) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp [et_e_zero]
  · rw [ite_eq_right hh]
    have hc : (2 * Real.pi * Complex.I * (h : ℂ)) ≠ 0 := by
      have hh' : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hh'
    have hrew : (fun t : ℝ => et_e ((h : ℝ) * t)) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (h : ℂ)) * (t : ℂ)) := by
      ext t
      unfold et_e
      congr 1
      push_cast
      ring
    rw [hrew, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * (h : ℂ)) * (1 : ℝ)) = 1 := by
      have ha : (2 * Real.pi * Complex.I * (h : ℂ)) * ((1 : ℝ) : ℂ) =
          (h : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [ha]
      exact Complex.exp_int_mul_two_pi_mul_I h
    have h0 : Complex.exp ((2 * Real.pi * Complex.I * (h : ℂ)) * (0 : ℝ)) = 1 := by
      simp
    rw [h1, h0, sub_self, zero_div]

private lemma et_integral_K2 (m : ℕ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(1 : ℝ), et_K2 m t) = (et_coeff m 0 : ℝ) := by
  have hc_int :
      (∫ t in (0 : ℝ)..(1 : ℝ), ((et_K2 m t : ℝ) : ℂ)) = (et_coeff m 0 : ℂ) := by
    simp_rw [et_K2_fourier m hm]
    rw [intervalIntegral.integral_finsetSum]
    · have h0mem : (0 : ℤ) ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [intervalIntegral.integral_const_mul, et_integral_e_unit 0]
        simp
      · intro h _ hh
        rw [intervalIntegral.integral_const_mul, et_integral_e_unit h, ite_eq_right hh, mul_zero]
      · intro h0
        exact absurd h0mem h0
    · intro h _
      exact (continuous_const.mul (et_continuous_e_mul (h : ℝ))).intervalIntegrable 0 1
  have hre := congrArg Complex.re hc_int
  have hre_int :
      (∫ t in (0 : ℝ)..(1 : ℝ), ((et_K2 m t : ℝ) : ℂ)).re =
        ∫ t in (0 : ℝ)..(1 : ℝ), et_K2 m t := by
    have hint : IntervalIntegrable (fun t : ℝ => ((et_K2 m t : ℝ) : ℂ)) MeasureTheory.volume 0 1 :=
      (Complex.continuous_ofReal.comp (et_K2_continuous m)).intervalIntegrable 0 1
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    simp
  rw [hre_int] at hre
  simpa using hre

private lemma et_coeff_le_zero (m : ℕ) (hm : 1 ≤ m) (h : ℤ) :
    et_coeff m h ≤ et_coeff m 0 := by
  by_cases hmem : h ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)
  · have hc_int :
        (∫ t in (0 : ℝ)..(1 : ℝ), ((et_K2 m t : ℝ) : ℂ) * et_e (-(h : ℝ) * t)) =
          (et_coeff m h : ℂ) := by
      have hrew : ∀ t : ℝ,
          ((et_K2 m t : ℝ) : ℂ) * et_e (-(h : ℝ) * t) =
            ∑ k ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
              (et_coeff m k : ℂ) * et_e (((k - h : ℤ) : ℝ) * t) := by
        intro t
        rw [et_K2_fourier m hm t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← et_e_add]
        congr 2
        push_cast
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single h]
        · rw [intervalIntegral.integral_const_mul, sub_self, et_integral_e_unit 0]
          simp
        · intro k _ hkh
          have hne : k - h ≠ 0 := sub_ne_zero.mpr hkh
          rw [intervalIntegral.integral_const_mul, et_integral_e_unit (k - h), ite_eq_right hne, mul_zero]
        · intro hnot
          exact absurd hmem hnot
      · intro k _
        exact (continuous_const.mul (et_continuous_e_mul ((k - h : ℤ) : ℝ))).intervalIntegrable 0 1
    have hle_real : (et_coeff m h : ℝ) ≤ (et_coeff m 0 : ℝ) := by
      calc (et_coeff m h : ℝ) = ‖(et_coeff m h : ℂ)‖ := by simp
        _ = ‖∫ t in (0 : ℝ)..(1 : ℝ), ((et_K2 m t : ℝ) : ℂ) * et_e (-(h : ℝ) * t)‖ := by
            rw [hc_int]
        _ ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ‖((et_K2 m t : ℝ) : ℂ) * et_e (-(h : ℝ) * t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ = ∫ t in (0 : ℝ)..(1 : ℝ), et_K2 m t := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (et_K2_nonneg m t),
              et_norm_e, mul_one]
        _ = (et_coeff m 0 : ℝ) := et_integral_K2 m hm
    exact_mod_cast hle_real
  · have hzero : et_coeff m h = 0 := by
      unfold et_coeff
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      unfold et_quad at hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      unfold et_freq at heq
      rw [Finset.mem_Icc] at hmem
      omega
    omega

private lemma et_coeff_zero_lower (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ 3 ≤ 2 * (et_coeff m 0 : ℝ) := by
  set S2 : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let cnt : ℕ → ℕ := fun s => (S2.filter (fun p => p.1 + p.2 = s)).card
  have hsum_cnt : ∑ s ∈ Finset.range (2 * m), cnt s = m ^ 2 := by
    have hmaps : ∀ p ∈ S2, p.1 + p.2 ∈ Finset.range (2 * m) := by
      intro p hp
      simp only [S2, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    simp only [S2, Finset.card_product, Finset.card_range, ← sq] at h1
    exact h1.symm
  have hsum_sq : ∑ s ∈ Finset.range (2 * m), cnt s ^ 2 = et_coeff m 0 := by
    have hsq_card : ∀ s ∈ Finset.range (2 * m),
        cnt s ^ 2 =
          ((et_quad m).filter (fun p => p.1.1 + p.2.1 = s ∧ p.1.2 + p.2.2 = s)).card := by
      intro s _
      rw [sq]
      have hprod :
          cnt s * cnt s =
            ((S2.filter (fun q => q.1 + q.2 = s)) ×ˢ (S2.filter (fun q => q.1 + q.2 = s))).card := by
        rw [Finset.card_product]
      rw [hprod]
      refine Finset.card_bij (fun x _ => ((x.1.1, x.2.1), (x.1.2, x.2.2))) ?_ ?_ ?_
      · intro x hx
        simp only [S2, et_quad, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨⟨⟨hx.1.1.1, hx.2.1.1⟩, ⟨hx.1.1.2, hx.2.1.2⟩⟩, hx.1.2, hx.2.2⟩
      · intro x₁ _ x₂ _ heq
        rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
        rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨⟨heq.1.1, heq.2.1⟩, ⟨heq.1.2, heq.2.2⟩⟩
      · intro p hp
        simp only [S2, et_quad, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)),
          ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩, ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩, rfl⟩
    rw [Finset.sum_congr rfl hsq_card]
    have hmaps : ∀ p ∈ (et_quad m).filter (fun p => et_freq p = 0),
        p.1.1 + p.2.1 ∈ Finset.range (2 * m) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      simp only [et_quad, Finset.mem_product, Finset.mem_range] at hp' ⊢
      omega
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    unfold et_coeff
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold et_freq
    constructor
    · rintro ⟨hp, h1, h2⟩
      exact ⟨⟨hp, by omega⟩, h1⟩
    · rintro ⟨⟨hp, h0⟩, h1⟩
      exact ⟨hp, h1, by omega⟩
  have hcs :
      (∑ s ∈ Finset.range (2 * m), (cnt s : ℝ)) ^ 2 ≤
        ((Finset.range (2 * m)).card : ℝ) * ∑ s ∈ Finset.range (2 * m), (cnt s : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ s ∈ Finset.range (2 * m), ∑ t ∈ Finset.range (2 * m),
        ((cnt s : ℝ) - (cnt t : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        (∑ s ∈ Finset.range (2 * m), ∑ t ∈ Finset.range (2 * m),
            ((cnt s : ℝ) - (cnt t : ℝ)) ^ 2) =
          2 * ((Finset.range (2 * m)).card : ℝ) * (∑ s ∈ Finset.range (2 * m), (cnt s : ℝ) ^ 2) -
            2 * (∑ s ∈ Finset.range (2 * m), (cnt s : ℝ)) ^ 2 := by
      have hinner : ∀ s : ℕ,
          (∑ t ∈ Finset.range (2 * m), ((cnt s : ℝ) - (cnt t : ℝ)) ^ 2) =
            ((Finset.range (2 * m)).card : ℝ) * (cnt s : ℝ) ^ 2 -
              2 * (cnt s : ℝ) * (∑ t ∈ Finset.range (2 * m), (cnt t : ℝ)) +
              ∑ t ∈ Finset.range (2 * m), (cnt t : ℝ) ^ 2 := by
        intro s
        have h1 : ∀ t : ℕ, ((cnt s : ℝ) - (cnt t : ℝ)) ^ 2 =
            (cnt s : ℝ) ^ 2 - 2 * (cnt s : ℝ) * (cnt t : ℝ) + (cnt t : ℝ) ^ 2 := fun t => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hsum_cnt_r : (∑ s ∈ Finset.range (2 * m), (cnt s : ℝ)) = (m : ℝ) ^ 2 := by
    exact_mod_cast hsum_cnt
  have hsum_sq_r : (∑ s ∈ Finset.range (2 * m), (cnt s : ℝ) ^ 2) = (et_coeff m 0 : ℝ) := by
    exact_mod_cast hsum_sq
  rw [hsum_cnt_r, hsum_sq_r, Finset.card_range] at hcs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs' : (m : ℝ) * ((m : ℝ) ^ 3) ≤ (m : ℝ) * (2 * (et_coeff m 0 : ℝ)) := by
    push_cast at hcs
    linarith
  exact le_of_mul_le_mul_left hcs' hm_pos

private lemma et_K2_tail_bound (m : ℕ) (hm : 2 ≤ m) :
    (∫ t in (1 / (m : ℝ))..(1 / 2 : ℝ), et_K2 m t) ≤ (m : ℝ) ^ 3 / 48 := by
  set δ : ℝ := 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    simp only [δ]
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpt : ∀ t ∈ Set.Icc δ (1 / 2 : ℝ), et_K2 m t ≤ 1 / (16 * t ^ 4) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have habs : |t| = t := abs_of_pos ht_pos
    have hdir := et_dirichlet_sum_bound m t (by rw [habs]; exact ht_pos) (by rw [habs]; exact ht.2)
    rw [habs] at hdir
    unfold et_K2
    have hnn : 0 ≤ ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ := norm_nonneg _
    have h1 : ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ^ 2 ≤ (1 / (2 * t)) ^ 2 := by
      nlinarith
    have h2 : (‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖ ^ 2) ^ 2 ≤ ((1 / (2 * t)) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ‖∑ k ∈ Finset.range m, et_e ((k : ℝ) * t)‖]
    have h3 : ((1 / (2 * t)) ^ 2) ^ 2 = 1 / (16 * t ^ 4) := by
      field_simp [ht_pos.ne']
      ring
    linarith
  have hcont_rhs : ContinuousOn (fun t : ℝ => 1 / (16 * t ^ 4)) (Set.uIcc δ (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le hδ_le]
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_pow 4)) ?_
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    exact mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 4 ht_pos.ne')
  have hle_int :
      (∫ t in δ..(1 / 2 : ℝ), et_K2 m t) ≤ ∫ t in δ..(1 / 2 : ℝ), 1 / (16 * t ^ 4) :=
    intervalIntegral.integral_mono_on hδ_le ((et_K2_continuous m).intervalIntegrable _ _)
      (hcont_rhs.intervalIntegrable) hpt
  have hderiv : ∀ t ∈ Set.uIcc δ (1 / 2 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 / (48 * x ^ 3))) (1 / (16 * t ^ 4)) t := by
    intro t ht
    rw [Set.uIcc_of_le hδ_le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have hpow : HasDerivAt (fun x : ℝ => 48 * x ^ 3) (48 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul 48
    have hinv := hpow.inv (by positivity : 48 * t ^ 3 ≠ 0)
    have hneg := hinv.neg
    convert hneg using 1
    · ext x
      simp [one_div]
    · field_simp [ht_pos.ne']
      ring
  have heval :
      (∫ t in δ..(1 / 2 : ℝ), 1 / (16 * t ^ 4)) =
        -(1 / (48 * (1 / 2 : ℝ) ^ 3)) - -(1 / (48 * δ ^ 3)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_rhs.intervalIntegrable)
  have hcalc : -(1 / (48 * (1 / 2 : ℝ) ^ 3)) - -(1 / (48 * δ ^ 3)) ≤ (m : ℝ) ^ 3 / 48 := by
    have hδ3 : 1 / (48 * δ ^ 3) = (m : ℝ) ^ 3 / 48 := by
      simp only [δ]
      field_simp [hm_pos.ne']
    linarith
  linarith

private noncomputable def et_J (m : ℕ) (t : ℝ) : ℝ :=
  et_K2 m t / (et_coeff m 0 : ℝ)

private noncomputable def et_ind (u L t : ℝ) : ℝ :=
  if Int.fract (t - u) < L then 1 else 0

private lemma et_ind_periodic (v M y : ℝ) :
    Function.Periodic (fun s : ℝ => et_ind (v + s) M y) 1 := by
  intro s
  dsimp only
  unfold et_ind
  have hrew : y - (v + (s + 1)) = (y - (v + s)) + ((-1 : ℤ) : ℝ) := by push_cast; ring
  rw [hrew, Int.fract_add_intCast]

private lemma et_ind_measurable (v M y : ℝ) :
    Measurable (fun s : ℝ => et_ind (v + s) M y) := by
  unfold et_ind
  have hfrac : Measurable (fun s : ℝ => Int.fract (y - (v + s))) :=
    (measurable_const.sub (measurable_const.add measurable_id)).fract
  exact Measurable.ite (hfrac measurableSet_Iio) measurable_const measurable_const

private lemma et_ind_iff_Ico (a b y : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (a ≤ Int.fract y ∧ Int.fract y < b) ↔ Int.fract (y - a) < b - a := by
  set f : ℝ := Int.fract y
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hf1 : f < 1 := Int.fract_lt_one y
  have hy : y - a = (f - a) + (⌊y⌋ : ℝ) := by
    simp only [f, Int.fract]
    ring
  rw [hy, Int.fract_add_intCast]
  rcases le_or_gt a f with h | h
  · have hfa0 : 0 ≤ f - a := by linarith
    have hfa1 : f - a < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨hfa0, hfa1⟩]
    constructor
    · intro h1; linarith
    · intro h1; exact ⟨h, by linarith⟩
  · have hfa0 : 0 ≤ f - a + 1 := by linarith
    have hfa1 : f - a + 1 < 1 := by linarith
    have hfeq : Int.fract (f - a) = f - a + 1 := by
      have hshift : f - a = (f - a + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      conv_lhs => rw [hshift]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hfa0, hfa1⟩]
    rw [hfeq]
    constructor
    · intro h1; linarith
    · intro h1; linarith

private lemma et_ind_complement (u L t : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    et_ind u L t + et_ind (u + L) (1 - L) t = 1 := by
  unfold et_ind
  set r : ℝ := Int.fract (t - u)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have ht : t - (u + L) = (r - L) + (⌊t - u⌋ : ℝ) := by
    simp only [r, Int.fract]
    ring
  rw [ht, Int.fract_add_intCast]
  by_cases h : r < L
  · have h0 : 0 ≤ r - L + 1 := by linarith
    have h1 : r - L + 1 < 1 := by linarith
    have hfeq : Int.fract (r - L) = r - L + 1 := by
      have hshift : r - L = (r - L + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      conv_lhs => rw [hshift]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]
    rw [ite_eq_left h, hfeq, ite_eq_right (by linarith)]
    ring
  · have h0 : 0 ≤ r - L := by linarith
    have h1 : r - L < 1 := by linarith
    rw [ite_eq_right h, Int.fract_eq_self.mpr ⟨h0, h1⟩, ite_eq_left (by linarith)]
    ring

private lemma et_ind_enlarge (u L δ s t : ℝ) (hL1 : L + 2 * δ ≤ 1)
    (hs1 : -δ ≤ s) (hs2 : s ≤ δ) :
    et_ind u L t ≤ et_ind (u - δ + s) (L + 2 * δ) t := by
  unfold et_ind
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    set r : ℝ := Int.fract (t - u)
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have ht : t - (u - δ + s) = (r + (δ - s)) + (⌊t - u⌋ : ℝ) := by
      simp only [r, Int.fract]
      ring
    rw [ht, Int.fract_add_intCast] at h2
    have h0 : 0 ≤ r + (δ - s) := by linarith
    have hlt : r + (δ - s) < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨h0, hlt⟩] at h2
    linarith
  · norm_num
  · exact le_rfl

private lemma et_integral_e_mul_ind (v M y : ℝ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (h : ℤ) :
    (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_e ((h : ℝ) * s) * (et_ind (v + s) M y : ℂ)) =
      et_e ((h : ℝ) * (y - v)) * ∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r) := by
  have hper : Function.Periodic
      (fun s : ℝ => et_e ((h : ℝ) * s) * (et_ind (v + s) M y : ℂ)) 1 := by
    intro s
    dsimp only
    have h1 := et_e_periodic h s
    have h2 := et_ind_periodic v M y s
    dsimp only at h1 h2
    rw [h1, h2]
  have hshift := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) (y - v - 1)
  have ha1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have ha2 : (y - v - 1) + 1 = y - v := by ring
  rw [ha1, ha2] at hshift
  rw [hshift]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => et_e ((h : ℝ) * ((y - v) - r)) *
      (if Int.fract r < M then (1 : ℂ) else 0))
    (a := y - v - 1) (b := y - v) (y - v)
  have hsub_lhs :
      (∫ s in (y - v - 1)..(y - v), et_e ((h : ℝ) * s) * (et_ind (v + s) M y : ℂ)) =
        ∫ s in (y - v - 1)..(y - v),
          et_e ((h : ℝ) * ((y - v) - ((y - v) - s))) *
            (if Int.fract ((y - v) - s) < M then (1 : ℂ) else 0) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold et_ind
    have h1 : (y - v) - ((y - v) - s) = s := by ring
    have h2 : (y - v) - s = y - (v + s) := by ring
    rw [h1, h2]
    split_ifs <;> simp
  rw [hsub_lhs, hsub]
  have hb0 : (y - v) - (y - v) = 0 := by ring
  have hb1 : (y - v) - (y - v - 1) = 1 := by ring
  rw [hb0, hb1]
  have hint_fn : ∀ a' b' : ℝ,
      IntervalIntegrable
        (fun r : ℝ => et_e ((h : ℝ) * ((y - v) - r)) *
          (if Int.fract r < M then (1 : ℂ) else 0))
        MeasureTheory.volume a' b' := by
    intro a' b'
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
    · have hmeas1 : Measurable (fun r : ℝ => et_e ((h : ℝ) * ((y - v) - r))) := by
        unfold et_e
        fun_prop
      have hmeas2 : Measurable (fun r : ℝ => if Int.fract r < M then (1 : ℂ) else 0) :=
        Measurable.ite (measurable_fract measurableSet_Iio) measurable_const measurable_const
      exact (hmeas1.mul hmeas2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun r => ?_
      dsimp only
      rw [norm_mul, et_norm_e, one_mul]
      split_ifs <;> simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 M) (hint_fn M 1)]
  have hpart1 :
      (∫ r in (0 : ℝ)..M,
          et_e ((h : ℝ) * ((y - v) - r)) * (if Int.fract r < M then (1 : ℂ) else 0)) =
        ∫ r in (0 : ℝ)..M, et_e ((h : ℝ) * (y - v)) * et_e (-(h : ℝ) * r) := by
    refine intervalIntegral.integral_congr_uIoo fun r hr => ?_
    rw [Set.uIoo_of_le hM0] at hr
    have hfr : Int.fract r = r := Int.fract_eq_self.mpr ⟨hr.1.le, hr.2.trans_le hM1⟩
    rw [hfr, ite_eq_left hr.2]
    simp only [mul_one, ← et_e_add]
    congr 1
    ring
  have hpart2 :
      (∫ r in M..(1 : ℝ),
          et_e ((h : ℝ) * ((y - v) - r)) * (if Int.fract r < M then (1 : ℂ) else 0)) = 0 := by
    have h0 :
        (∫ r in M..(1 : ℝ),
            et_e ((h : ℝ) * ((y - v) - r)) * (if Int.fract r < M then (1 : ℂ) else 0)) =
          ∫ _r in M..(1 : ℝ), (0 : ℂ) := by
      refine intervalIntegral.integral_congr_uIoo fun r hr => ?_
      rw [Set.uIoo_of_le hM1] at hr
      have hfr : Int.fract r = r := Int.fract_eq_self.mpr ⟨hM0.trans hr.1.le, hr.2⟩
      rw [hfr, ite_eq_right (not_lt.mpr hr.1.le)]
      simp
    rw [h0]
    simp
  rw [hpart1, hpart2, add_zero, intervalIntegral.integral_const_mul]

private lemma et_norm_integral_e_le (M : ℝ) (h : ℤ) (hh : h ≠ 0) :
    ‖∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r)‖ ≤ 1 / |(h : ℝ)| := by
  have hc : (-(2 * Real.pi * Complex.I * (h : ℂ))) ≠ 0 := by
    have hh' : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hh')
  have hrew : (fun r : ℝ => et_e (-(h : ℝ) * r)) =
      fun r : ℝ => Complex.exp ((-(2 * Real.pi * Complex.I * (h : ℂ))) * (r : ℂ)) := by
    ext r
    unfold et_e
    congr 1
    push_cast
    ring
  rw [hrew, integral_exp_mul_complex hc, norm_div]
  have hnum : ‖Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ)) * (M : ℝ)) -
      Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ)) * (0 : ℝ))‖ ≤ 2 := by
    have h1 : Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ)) * (M : ℝ)) = et_e (-(h : ℝ) * M) := by
      unfold et_e
      congr 1
      push_cast
      ring
    have h0 : Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ)) * (0 : ℝ)) = 1 := by simp
    rw [h1, h0]
    calc ‖et_e (-(h : ℝ) * M) - 1‖ ≤ ‖et_e (-(h : ℝ) * M)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [et_norm_e, norm_one]; norm_num
  have hden : ‖-(2 * Real.pi * Complex.I * (h : ℂ))‖ = 2 * Real.pi * |(h : ℝ)| := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hden]
  have hh_pos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [div_le_div_iff₀ (by positivity) hh_pos]
  nlinarith

theorem Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ (N H : ℕ), 1 ≤ N → 1 ≤ H →
    ∀ (x : Fin N → ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      |((((Finset.univ.filter (fun n : Fin N =>
            a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) / (N : ℝ)) - (b - a))| ≤
        C * ((1 : ℝ) / ((H : ℝ) + 1) +
          Finset.sum (Finset.Icc 1 H) (fun h : ℕ =>
            ((1 : ℝ) / (h : ℝ)) *
              ‖(Finset.sum Finset.univ (fun n : Fin N =>
                Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n)))) / (N : ℂ)‖))) := by
  refine ⟨20, by norm_num, fun N H hN hH x a b ha hab hb => ?_⟩
  set S : ℝ :=
    Finset.sum (Finset.Icc 1 H) (fun h : ℕ =>
      ((1 : ℝ) / (h : ℝ)) *
        ‖(Finset.sum Finset.univ (fun n : Fin N =>
          Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n)))) / (N : ℂ)‖)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgoal_card :
      ∀ (P : Fin N → Prop) (dec : DecidablePred P),
        (∀ n, P n ↔ Int.fract (x n - a) < b - a) →
        ((@Finset.filter (Fin N) P dec Finset.univ).card : ℝ) = ∑ n : Fin N, et_ind a (b - a) (x n) := by
    intro P dec hP
    unfold et_ind
    rw [Finset.sum_boole]
    congr 1
    refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP n
  rw [hgoal_card _ _ fun n => et_ind_iff_Ico a b (x n) ha hab hb]
  have htriv_card :
      |((∑ n : Fin N, et_ind a (b - a) (x n)) / (N : ℝ)) - (b - a)| ≤ 1 := by
    have hcle : (∑ n : Fin N, et_ind a (b - a) (x n)) ≤ (N : ℝ) := by
      calc (∑ n : Fin N, et_ind a (b - a) (x n))
          ≤ ∑ _n : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              unfold et_ind; split_ifs <;> norm_num
        _ = (N : ℝ) := by simp
    have hdiv_le : (∑ n : Fin N, et_ind a (b - a) (x n)) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr hcle
    have hdiv_nn : 0 ≤ (∑ n : Fin N, et_ind a (b - a) (x n)) / (N : ℝ) := by
      refine div_nonneg (Finset.sum_nonneg fun n _ => ?_) hN_pos.le
      unfold et_ind; split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  by_cases hH4 : H < 4
  · have hH_le : (H : ℝ) + 1 ≤ 4 := by
      have : (H : ℝ) ≤ 3 := by exact_mod_cast (show H ≤ 3 by omega)
      linarith
    have h14 : (1 : ℝ) / 4 ≤ 1 / ((H : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hH_le
    linarith
  · push Not at hH4
    set m : ℕ := H / 2
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m - 2 ≤ H := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff0_lower : (m : ℝ) ^ 3 ≤ 2 * (et_coeff m 0 : ℝ) := et_coeff_zero_lower m hm1
    have hcoeff0_pos : (0 : ℝ) < (et_coeff m 0 : ℝ) := by nlinarith [pow_pos hm_pos 3]
    set δ : ℝ := 1 / (m : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      simp only [δ]
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hJ_nn : ∀ s : ℝ, 0 ≤ et_J m s := fun s => div_nonneg (et_K2_nonneg m s) hcoeff0_pos.le
    have hJ_cont : Continuous (et_J m) := (et_K2_continuous m).div_const _
    have hJ_int1 : (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s) = 1 := by
      have hper : Function.Periodic (et_K2 m) 1 := et_K2_periodic m
      have hsh := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
      have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h12, zero_add] at hsh
      unfold et_J
      rw [intervalIntegral.integral_div, hsh, et_integral_K2 m hm1, div_self hcoeff0_pos.ne']
    have hJ_tail_right : (∫ s in δ..(1 / 2 : ℝ), et_J m s) ≤ 1 / 24 := by
      unfold et_J
      rw [intervalIntegral.integral_div]
      have h1 := et_K2_tail_bound m hm2
      rw [div_le_div_iff₀ hcoeff0_pos (by norm_num)]
      nlinarith [hcoeff0_lower, h1]
    have hJ_tail_left : (∫ s in (-1 / 2 : ℝ)..(-δ), et_J m s) ≤ 1 / 24 := by
      have hcomp := intervalIntegral.integral_comp_neg (f := et_J m) (a := δ) (b := 1 / 2)
      have heven : ∀ s : ℝ, et_J m (-s) = et_J m s := fun s => by
        unfold et_J
        rw [et_K2_even]
      simp_rw [heven] at hcomp
      have hneg12 : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
      rw [hneg12] at hcomp
      rw [← hcomp]
      exact hJ_tail_right
    have hJ_mid : (11 / 12 : ℝ) ≤ ∫ s in (-δ)..δ, et_J m s := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (-δ))
        (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) δ)
        (hJ_cont.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2))
      linarith
    let Δ : ℝ → ℝ → ℝ := fun u L =>
      ((∑ n : Fin N, et_ind u L (x n)) / (N : ℝ)) - L
    have hΔ_le_one : ∀ u L : ℝ, 0 ≤ L → L ≤ 1 → Δ u L ≤ 1 := by
      intro u L hL0 _
      dsimp only [Δ]
      have hsum_le : (∑ n : Fin N, et_ind u L (x n)) ≤ (N : ℝ) := by
        calc (∑ n : Fin N, et_ind u L (x n))
            ≤ ∑ _n : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
                unfold et_ind; split_ifs <;> norm_num
          _ = (N : ℝ) := by simp
      have hdiv : (∑ n : Fin N, et_ind u L (x n)) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hsum_le
      linarith
    have hΔ_comp : ∀ u L : ℝ, 0 ≤ L → L ≤ 1 → Δ (u + L) (1 - L) = -Δ u L := by
      intro u L hL0 hL1
      dsimp only [Δ]
      have hsum : (∑ n : Fin N, et_ind u L (x n)) + (∑ n : Fin N, et_ind (u + L) (1 - L) (x n)) =
          (N : ℝ) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [et_ind_complement u L _ hL0 hL1]
        simp
      have hdiv : ((∑ n : Fin N, et_ind u L (x n)) +
          (∑ n : Fin N, et_ind (u + L) (1 - L) (x n))) / (N : ℝ) = 1 := by
        rw [hsum, div_self hN_pos.ne']
      rw [add_div] at hdiv
      linarith
    set Dset : Set ℝ := {d : ℝ | ∃ u L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ d = Δ u L}
    have hDset_ne : Dset.Nonempty := ⟨Δ 0 0, 0, 0, le_rfl, zero_le_one, rfl⟩
    have hDset_bdd : BddAbove Dset := by
      refine ⟨1, ?_⟩
      rintro d ⟨u, L, hL0, hL1, rfl⟩
      exact hΔ_le_one u L hL0 hL1
    set D : ℝ := sSup Dset
    have hΔ_le_D : ∀ u L : ℝ, 0 ≤ L → L ≤ 1 → Δ u L ≤ D :=
      fun u L hL0 hL1 => le_csSup hDset_bdd ⟨u, L, hL0, hL1, rfl⟩
    have hnegD_le_Δ : ∀ u L : ℝ, 0 ≤ L → L ≤ 1 → -D ≤ Δ u L := by
      intro u L hL0 hL1
      have h1 := hΔ_le_D (u + L) (1 - L) (by linarith) (by linarith)
      rw [hΔ_comp u L hL0 hL1] at h1
      linarith
    have hD_nn : 0 ≤ D := by
      have h0 : Δ 0 0 = 0 := by
        dsimp only [Δ]
        have hsum0 : (∑ n : Fin N, et_ind 0 0 (x n)) = 0 := by
          refine Finset.sum_eq_zero fun n _ => ?_
          unfold et_ind
          rw [ite_eq_right (not_lt.mpr (Int.fract_nonneg _))]
        rw [hsum0]
        simp
      have := hΔ_le_D 0 0 le_rfl zero_le_one
      linarith
    have hconv_upper : ∀ v M : ℝ, 0 ≤ M → M ≤ 1 →
        (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * Δ (v + s) M) ≤ 2 * S := by
      intro v M hM0 hM1
      have hint_term : ∀ n : Fin N, ∀ a' b' : ℝ,
          IntervalIntegrable (fun s : ℝ => et_J m s * et_ind (v + s) M (x n))
            MeasureTheory.volume a' b' := by
        intro n a' b'
        refine (intervalIntegrable_const (c := (m : ℝ) ^ 4 / (et_coeff m 0 : ℝ))).mono_fun' ?_ ?_
        · exact (hJ_cont.measurable.mul (et_ind_measurable v M (x n))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun s => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn s)]
          have hind_le : |et_ind (v + s) M (x n)| ≤ 1 := by
            unfold et_ind; split_ifs <;> simp
          have hJ_le : et_J m s ≤ (m : ℝ) ^ 4 / (et_coeff m 0 : ℝ) :=
            div_le_div_of_nonneg_right (et_K2_le_pow_four m s) hcoeff0_pos.le
          have h1 : et_J m s * |et_ind (v + s) M (x n)| ≤ et_J m s * 1 :=
            mul_le_mul_of_nonneg_left hind_le (hJ_nn s)
          linarith
      have hrew_Δ : ∀ s : ℝ,
          et_J m s * Δ (v + s) M =
            (∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n))) - M * et_J m s := by
        intro s
        dsimp only [Δ]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      simp_rw [hrew_Δ]
      have hsum_int : IntervalIntegrable
          (fun s : ℝ => ∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n)))
          MeasureTheory.volume (-1 / 2) (1 / 2) := by
        have hfun_eq :
            (fun s : ℝ => ∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n))) =
              ∑ n : Fin N, fun s : ℝ => (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n)) := by
          ext s
          simp only [Finset.sum_apply]
        rw [hfun_eq]
        exact IntervalIntegrable.sum Finset.univ
          (fun n _ => (hint_term n (-1 / 2) (1 / 2)).const_mul (1 / (N : ℝ)))
      rw [intervalIntegral.integral_sub hsum_int ((hJ_cont.intervalIntegrable _ _).const_mul M)]
      rw [intervalIntegral.integral_finsetSum (fun n _ => (hint_term n _ _).const_mul _),
        intervalIntegral.integral_const_mul, hJ_int1, mul_one]
      have hcomplex_term : ∀ n : Fin N,
          ((∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n) : ℝ) : ℂ) =
            (M : ℂ) + ∑ h ∈ (Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).erase 0,
              ((et_coeff m h : ℂ) / (et_coeff m 0 : ℂ)) * et_e ((h : ℝ) * (x n - v)) *
                ∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r) := by
        intro n
        have hlift :
            ((∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n) : ℝ) : ℂ) =
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                ((et_J m s : ℝ) : ℂ) * (et_ind (v + s) M (x n) : ℂ) := by
          rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm (hint_term n _ _)]
          simp
        rw [hlift]
        have hexp : ∀ s : ℝ,
            ((et_J m s : ℝ) : ℂ) * (et_ind (v + s) M (x n) : ℂ) =
              ∑ h ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
                ((et_coeff m h : ℂ) / (et_coeff m 0 : ℂ)) *
                  (et_e ((h : ℝ) * s) * (et_ind (v + s) M (x n) : ℂ)) := by
          intro s
          unfold et_J
          rw [Complex.ofReal_div, Complex.ofReal_natCast, et_K2_fourier m hm1 s,
            Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          ring
        simp_rw [hexp]
        have hint_h : ∀ h ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2),
            IntervalIntegrable
              (fun s : ℝ => ((et_coeff m h : ℂ) / (et_coeff m 0 : ℂ)) *
                (et_e ((h : ℝ) * s) * (et_ind (v + s) M (x n) : ℂ)))
              MeasureTheory.volume (-1 / 2) (1 / 2) := by
          intro h _
          refine IntervalIntegrable.const_mul ?_ _
          refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
          · exact ((et_continuous_e_mul (h : ℝ)).measurable.mul
              (Complex.continuous_ofReal.measurable.comp (et_ind_measurable v M (x n)))).aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun s => ?_
            dsimp only
            rw [norm_mul, et_norm_e, one_mul, Complex.norm_real]
            unfold et_ind; split_ifs <;> simp
        rw [intervalIntegral.integral_finsetSum hint_h]
        have h0mem : (0 : ℤ) ∈ Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2) := by
          rw [Finset.mem_Icc]
          omega
        rw [← Finset.add_sum_erase _ _ h0mem]
        have h0val :
            (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                ((et_coeff m 0 : ℂ) / (et_coeff m 0 : ℂ)) *
                  (et_e (((0 : ℤ) : ℝ) * s) * (et_ind (v + s) M (x n) : ℂ))) = (M : ℂ) := by
          rw [intervalIntegral.integral_const_mul, et_integral_e_mul_ind v M (x n) hM0 hM1 0]
          have hc0 : (et_coeff m 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcoeff0_pos.ne'
          simp [hc0, et_e_zero]
        rw [h0val]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [intervalIntegral.integral_const_mul, et_integral_e_mul_ind v M (x n) hM0 hM1 h]
        ring
      have htot_c :
          (((∑ n : Fin N, (1 / (N : ℝ)) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n)) - M : ℝ) : ℂ) =
            ∑ h ∈ (Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).erase 0,
              ((et_coeff m h : ℂ) / (et_coeff m 0 : ℂ)) * et_e (-(h : ℝ) * v) *
                (∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r)) *
                ((∑ n : Fin N, et_e ((h : ℝ) * x n)) / (N : ℂ)) := by
        have hlhs_c :
            (((∑ n : Fin N, (1 / (N : ℝ)) *
                ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n)) - M : ℝ) : ℂ) =
              (∑ n : Fin N, (1 / (N : ℂ)) *
                ((∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n) : ℝ) : ℂ)) -
                (M : ℂ) := by
          push_cast
          rfl
        rw [hlhs_c]
        simp_rw [hcomplex_term, mul_add, Finset.sum_add_distrib]
        have hM_cancel : (∑ _n : Fin N, (1 / (N : ℂ)) * (M : ℂ)) = (M : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hNc]
        rw [hM_cancel, add_sub_cancel_left]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        symm
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hsplit_e : et_e ((h : ℝ) * (x n - v)) = et_e (-(h : ℝ) * v) * et_e ((h : ℝ) * x n) := by
          rw [← et_e_add]
          congr 1
          ring
        rw [hsplit_e]
        ring
      have hnorm_tot :
          |(∑ n : Fin N, (1 / (N : ℝ)) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n)) - M| ≤
            ∑ h ∈ (Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).erase 0,
              (1 / |(h : ℝ)|) * ‖(∑ n : Fin N, et_e ((h : ℝ) * x n)) / (N : ℂ)‖ := by
        have h1 : |(∑ n : Fin N, (1 / (N : ℝ)) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n)) - M| =
            ‖(((∑ n : Fin N, (1 / (N : ℝ)) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n)) - M : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h1, htot_c]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        have hh_ne : h ≠ 0 := (Finset.mem_erase.mp hh).1
        rw [norm_mul, norm_mul, norm_mul, et_norm_e, mul_one, norm_div]
        have hcr : ‖(et_coeff m h : ℂ)‖ / ‖(et_coeff m 0 : ℂ)‖ ≤ 1 := by
          simp only [Complex.norm_natCast]
          exact (div_le_one hcoeff0_pos).mpr (by exact_mod_cast et_coeff_le_zero m hm1 h)
        have hint_le := et_norm_integral_e_le M h hh_ne
        have hprod1 : (‖(et_coeff m h : ℂ)‖ / ‖(et_coeff m 0 : ℂ)‖) *
            ‖∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r)‖ ≤ 1 / |(h : ℝ)| := by
          calc (‖(et_coeff m h : ℂ)‖ / ‖(et_coeff m 0 : ℂ)‖) *
                ‖∫ r in (0 : ℝ)..M, et_e (-(h : ℝ) * r)‖
              ≤ 1 * (1 / |(h : ℝ)|) :=
                mul_le_mul hcr hint_le (norm_nonneg _) zero_le_one
            _ = 1 / |(h : ℝ)| := one_mul _
        exact mul_le_mul_of_nonneg_right hprod1 (norm_nonneg _)
      have hsym_sum :
          (∑ h ∈ (Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).erase 0,
              (1 / |(h : ℝ)|) * ‖(∑ n : Fin N, et_e ((h : ℝ) * x n)) / (N : ℂ)‖) ≤ 2 * S := by
        set K : ℕ := 2 * m - 2
        have hpart :
            (Finset.Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).erase 0 =
              ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ))) ∪
                ((Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))) := by
          ext h
          simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hne, hlo, hhi⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · right
              refine ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩
            · left
              refine ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨k, ⟨hk1, hkK⟩, rfl⟩ | ⟨k, ⟨hk1, hkK⟩, rfl⟩)
            · exact ⟨by omega, by omega, by omega⟩
            · exact ⟨by omega, by omega, by omega⟩
        have hdisj : Disjoint
            ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)))
            ((Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))) := by
          rw [Finset.disjoint_left]
          intro h h1 h2
          rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        rw [hpart, Finset.sum_union hdisj]
        have hinj1 : Set.InjOn (fun k : ℕ => (k : ℤ)) (Finset.Icc 1 K) := fun _ _ _ _ h => by
          dsimp only at h
          omega
        have hinj2 : Set.InjOn (fun k : ℕ => -(k : ℤ)) (Finset.Icc 1 K) := fun _ _ _ _ h => by
          dsimp only at h
          omega
        rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
        have hpos_le :
            (∑ k ∈ Finset.Icc 1 K,
                (1 / |((k : ℤ) : ℝ)|) * ‖(∑ n : Fin N, et_e (((k : ℤ) : ℝ) * x n)) / (N : ℂ)‖) ≤ S := by
          have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 H := Finset.Icc_subset_Icc_right h2m_le
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq' ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), et_e,
            Complex.ofReal_mul, Complex.ofReal_natCast]
        have hneg_eq :
            (∑ k ∈ Finset.Icc 1 K,
                (1 / |((-(k : ℤ) : ℤ) : ℝ)|) *
                  ‖(∑ n : Fin N, et_e (((-(k : ℤ) : ℤ) : ℝ) * x n)) / (N : ℂ)‖) =
              ∑ k ∈ Finset.Icc 1 K,
                (1 / |((k : ℤ) : ℝ)|) * ‖(∑ n : Fin N, et_e (((k : ℤ) : ℝ) * x n)) / (N : ℂ)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have habs : |((-(k : ℤ) : ℤ) : ℝ)| = |((k : ℤ) : ℝ)| := by simp
          have hconj_sum :
              (∑ n : Fin N, et_e (((-(k : ℤ) : ℤ) : ℝ) * x n)) / (N : ℂ) =
                starRingEnd ℂ ((∑ n : Fin N, et_e (((k : ℤ) : ℝ) * x n)) / (N : ℂ)) := by
            rw [map_div₀, map_sum, map_natCast]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [et_e_conj]
            congr 1
            push_cast
            ring
          rw [habs, hconj_sum, Complex.norm_conj]
        rw [hneg_eq]
        linarith
      have hterm_eq :
          (∑ n : Fin N, ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n))) =
            ∑ n : Fin N, (1 / (N : ℝ)) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), et_J m s * et_ind (v + s) M (x n) := by
        refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
      rw [hterm_eq]
      exact (le_abs_self _).trans (hnorm_tot.trans hsym_sum)
    have hD_step : ∀ u L : ℝ, 0 ≤ L → L ≤ 1 →
        Δ u L ≤ (24 / 11 : ℝ) * S + 2 * δ + (1 / 11 : ℝ) * D := by
      intro u L hL0 hL1
      by_cases hsign : Δ u L ≤ 2 * δ
      · linarith
      · push Not at hsign
        by_cases hL2δ : L + 2 * δ ≤ 1
        · set v : ℝ := u - δ
          set M : ℝ := L + 2 * δ
          have hM0 : 0 ≤ M := by linarith
          have hM1 : M ≤ 1 := hL2δ
          have hup := hconv_upper v M hM0 hM1
          have hint_Δ : ∀ a' b' : ℝ,
              IntervalIntegrable (fun s : ℝ => et_J m s * Δ (v + s) M)
                MeasureTheory.volume a' b' := by
            intro a' b'
            have hrew : (fun s : ℝ => et_J m s * Δ (v + s) M) =
                fun s => (∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n))) -
                  M * et_J m s := by
              ext s; dsimp only [Δ]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
            rw [hrew]
            have hsum_i : IntervalIntegrable
                (fun s : ℝ => ∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n)))
                MeasureTheory.volume a' b' := by
              have hfun_eq :
                  (fun s : ℝ => ∑ n : Fin N, (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n))) =
                    ∑ n : Fin N, fun s : ℝ => (1 / (N : ℝ)) * (et_J m s * et_ind (v + s) M (x n)) := by
                ext s
                simp only [Finset.sum_apply]
              rw [hfun_eq]
              refine IntervalIntegrable.sum Finset.univ fun n _ => ?_
              refine IntervalIntegrable.const_mul ?_ _
              refine (intervalIntegrable_const (c := (m : ℝ) ^ 4 / (et_coeff m 0 : ℝ))).mono_fun' ?_ ?_
              · exact (hJ_cont.measurable.mul (et_ind_measurable v M (x n))).aestronglyMeasurable
              · refine Filter.Eventually.of_forall fun s => ?_
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn s)]
                have hind_le : |et_ind (v + s) M (x n)| ≤ 1 := by
                  unfold et_ind; split_ifs <;> simp
                have hJ_le : et_J m s ≤ (m : ℝ) ^ 4 / (et_coeff m 0 : ℝ) :=
                  div_le_div_of_nonneg_right (et_K2_le_pow_four m s) hcoeff0_pos.le
                have h1 : et_J m s * |et_ind (v + s) M (x n)| ≤ et_J m s * 1 :=
                  mul_le_mul_of_nonneg_left hind_le (hJ_nn s)
                linarith only [h1, hJ_le]
            exact hsum_i.sub ((hJ_cont.intervalIntegrable a' b').const_mul M)
          have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
            (hint_Δ (-1 / 2) (-δ)) (hint_Δ (-δ) δ)
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
            (hint_Δ (-1 / 2) δ) (hint_Δ δ (1 / 2))
          have hmid_lo :
              (∫ s in (-δ)..δ, et_J m s) * (Δ u L - 2 * δ) ≤
                ∫ s in (-δ)..δ, et_J m s * Δ (v + s) M := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_mono_on (by linarith only [hδ_pos])
              ((hJ_cont.intervalIntegrable (-δ) δ).mul_const _) (hint_Δ (-δ) δ) fun s hs => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hJ_nn s)
            dsimp only [Δ, v, M]
            have hsum_le : (∑ n : Fin N, et_ind u L (x n)) ≤
                ∑ n : Fin N, et_ind (u - δ + s) (L + 2 * δ) (x n) :=
              Finset.sum_le_sum fun n _ => et_ind_enlarge u L δ s (x n) hL2δ hs.1 hs.2
            have hdiv_le := div_le_div_of_nonneg_right hsum_le hN_pos.le
            linarith only [hdiv_le]
          have hleft_lo :
              (∫ s in (-1 / 2 : ℝ)..(-δ), et_J m s) * (-D) ≤
                ∫ s in (-1 / 2 : ℝ)..(-δ), et_J m s * Δ (v + s) M := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_mono_on (by linarith only [hδ_le])
              ((hJ_cont.intervalIntegrable (-1 / 2) (-δ)).mul_const _) (hint_Δ (-1 / 2) (-δ))
              fun s _ => mul_le_mul_of_nonneg_left (hnegD_le_Δ (v + s) M hM0 hM1) (hJ_nn s)
          have hright_lo :
              (∫ s in δ..(1 / 2 : ℝ), et_J m s) * (-D) ≤
                ∫ s in δ..(1 / 2 : ℝ), et_J m s * Δ (v + s) M := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_mono_on hδ_le
              ((hJ_cont.intervalIntegrable δ (1 / 2)).mul_const _) (hint_Δ δ (1 / 2))
              fun s _ => mul_le_mul_of_nonneg_left (hnegD_le_Δ (v + s) M hM0 hM1) (hJ_nn s)
          have hmid_val : (11 / 12 : ℝ) * (Δ u L - 2 * δ) ≤
              (∫ s in (-δ)..δ, et_J m s) * (Δ u L - 2 * δ) :=
            mul_le_mul_of_nonneg_right hJ_mid (by linarith only [hsign])
          have htail_lo : -(1 / 12 : ℝ) * D ≤
              (∫ s in (-1 / 2 : ℝ)..(-δ), et_J m s) * (-D) +
                (∫ s in δ..(1 / 2 : ℝ), et_J m s) * (-D) := by
            nlinarith only [hJ_tail_left, hJ_tail_right, hD_nn]
          linarith only [hup, hsplit1, hsplit2, hmid_lo, hleft_lo, hright_lo, hmid_val, htail_lo]
        · have h1mL : 1 - L ≤ 2 * δ := by linarith only [hL2δ]
          have hΔ_le : Δ u L ≤ 1 - L := by
            have h1 := hΔ_comp u L hL0 hL1
            have hsum_nn : 0 ≤ (∑ n : Fin N, et_ind (u + L) (1 - L) (x n)) / (N : ℝ) := by
              refine div_nonneg (Finset.sum_nonneg fun n _ => ?_) hN_pos.le
              unfold et_ind; split_ifs <;> norm_num
            have hneg : -(1 - L) ≤ Δ (u + L) (1 - L) := by
              dsimp only [Δ]
              linarith only [hsum_nn]
            linarith only [h1, hneg]
          linarith only [hΔ_le, h1mL, hS_nn, hD_nn]
    have hD_le : D ≤ (24 / 11 : ℝ) * S + 2 * δ + (1 / 11 : ℝ) * D := by
      refine csSup_le hDset_ne ?_
      rintro d ⟨u, L, hL0, hL1, rfl⟩
      exact hD_step u L hL0 hL1
    have hD_bound : D ≤ 3 * S + 3 * δ := by linarith only [hD_le, hS_nn, hδ_pos]
    have hδ_H : δ ≤ 3 / ((H : ℝ) + 1) := by
      simp only [δ]
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have hH_le : H + 1 ≤ 3 * m := by omega
      have hH_r : (H : ℝ) + 1 ≤ 3 * (m : ℝ) := by exact_mod_cast hH_le
      linarith only [hH_r]
    have hD_final : D ≤ 20 * (1 / ((H : ℝ) + 1) + S) := by
      have h3δ : 3 * δ ≤ 3 * (3 / ((H : ℝ) + 1)) := by linarith only [hδ_H]
      have h9 : 3 * (3 / ((H : ℝ) + 1)) = 9 * (1 / ((H : ℝ) + 1)) := by ring
      have hinv_nn : 0 ≤ 1 / ((H : ℝ) + 1) := by positivity
      linarith only [hD_bound, h3δ, h9, hinv_nn, hS_nn]
    have hΔ_eq :
        (((∑ n : Fin N, et_ind a (b - a) (x n)) / (N : ℝ)) - (b - a)) = Δ a (b - a) := rfl
    rw [hΔ_eq]
    have h1 := hΔ_le_D a (b - a) (by linarith) (by linarith)
    have h2 := hnegD_le_Δ a (b - a) (by linarith) (by linarith)
    have habs_le : |Δ a (b - a)| ≤ D := abs_le.mpr ⟨h2, h1⟩
    exact habs_le.trans hD_final
