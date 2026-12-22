import DiffusionLower.Revision20261203.AmbientLogisticLaw

/-! The logistic width is genuinely moment-paid: its second moment is
at most 4s², by comparison with the two-sided exponential envelope. -/

open MeasureTheory Set Filter Real

namespace DiffusionLower.Revision20261203

theorem ambient_logistic_mean_zero {s : ℝ} (hs : 0 < s) :
    (∫ y, y ∂ambientLogisticLaw s) = 0 := by
  rw [ambient_logistic_integral hs]
  let f := fun y => ambientLogistic s y*y
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f
  have he : (fun y => f (-y)) = fun y => -f y := by
    funext y
    unfold f
    rw [ambient_logistic_even hs, mul_neg]
  rw [he, integral_neg] at h
  change (∫ y, f y) = 0
  linarith

theorem ambient_logistic_second_moment {s : ℝ} (hs : 0 < s) :
    (∫ y, y^2 ∂ambientLogisticLaw s) ≤ 4*s^2 := by
  let f := fun y => ambientLogistic s y*y^2
  let g := fun y => y^2*exp (-y/s)
  have hgamma : (∫ y in Ioi 0, g y) = 2*s^3 := by
    have H := integral_rpow_mul_exp_neg_mul_Ioi (a := (3:ℝ)) (r := s⁻¹)
      (by norm_num) (inv_pos.mpr hs)
    have hG : Gamma 3 = 2 := by
      convert Gamma_nat_eq_factorial 2 using 1 <;> norm_num
    have he : g = fun y => y^2*exp (-(s⁻¹*y)) := by
      funext y
      unfold g
      congr 2
      ring
    rw [he]
    norm_num [hG, Real.rpow_natCast] at H
    simpa only [one_div, inv_inv, mul_comm] using H
  have hg : IntegrableOn g (Ioi (0:ℝ)) := by
    by_contra h
    rw [integral_undef h] at hgamma
    have hP : 0 < 2*s^3 := by positivity
    linarith
  have hf : Integrable f := (ambient_logistic_integrable_iff hs _).1 (ambient_logistic_L1_L2 hs).2
  have hPos : (∫ x in Ioi (0:ℝ), f x) ≤ 2*s^2 := by
    calc
      _ ≤ ∫ y in Ioi (0:ℝ), g y/s := by
        apply setIntegral_mono_on hf.integrableOn (hg.div_const s) measurableSet_Ioi
        intro y hy
        have hE := ambient_logistic_exp_envelope hs y
        rw [abs_of_nonneg hy.le] at hE
        unfold f g
        calc
          _ ≤ exp (-y/s)/s*y^2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [integral_div, hgamma]; field_simp [hs.ne']
  have hEven : (fun y => f (-y)) = f := by
    funext y
    unfold f
    rw [ambient_logistic_even hs, neg_sq]
  have hS : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0:ℝ) = Iio (0:ℝ) := by
    ext y; change 0 < -y ↔ y < 0; exact neg_pos
  have hm : (volume.restrict (Iio (0:ℝ))).map (Neg.neg : ℝ → ℝ) =
      volume.restrict (Ioi (0:ℝ)) := by
    rw [← hS, ← Measure.restrict_map (by fun_prop) measurableSet_Ioi,
      (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
  have hNeg : (∫ y in Iio (0:ℝ), f y) = ∫ y in Ioi (0:ℝ), f y := by
    rw [← hm, integral_map (by fun_prop) (by
      have hc := (ambient_logistic_continuous hs).mul (continuous_id.pow 2)
      exact hc.aestronglyMeasurable), hEven]
  rw [ambient_logistic_integral hs]
  change (∫ y, f y) ≤ _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  rw [integral_Iic_eq_integral_Iio, hNeg]
  linarith

end DiffusionLower.Revision20261203
