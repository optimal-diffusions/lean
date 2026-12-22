import DiffusionLower.Revision20261203.AmbientGaussianMoments

/-! The exact Gaussian convolution score derivative is conditional
variance divided by t² minus 1/t. -/

open MeasureTheory Filter Real Set

namespace DiffusionLower.Revision20261203

noncomputable def ambientGaussianZ (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  ambientGaussianMoment μ t (fun _ => 1) x

noncomputable def ambientGaussianMean (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  ambientGaussianMoment μ t id x/ambientGaussianZ μ t x

noncomputable def ambientGaussianVar (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  ambientGaussianMoment μ t (fun y => y^2) x/ambientGaussianZ μ t x -
    (ambientGaussianMean μ t x)^2

noncomputable def ambientGaussianScore (μ : Measure ℝ) (t x : ℝ) : ℝ :=
  (ambientGaussianMean μ t x-x)/t

theorem ambient_gaussian_log_score (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h1 : Integrable id μ) (x : ℝ) :
    HasDerivAt (fun y => log (ambientGaussianZ μ t y)) (ambientGaussianScore μ t x) x := by
  let Z := ambientGaussianZ μ t
  let M := ambientGaussianMoment μ t id
  have hZ : 0 < Z x := ambient_gaussian_normalizer_pos μ ht x
  have hD : HasDerivAt Z ((-x/t)*Z x+(1/t)*M x) x := by
    have h1' : Integrable (fun y : ℝ => y*1) μ := by simpa only [mul_one] using
      (show Integrable (fun y : ℝ => y) μ from h1)
    have h := ambient_gaussian_moment_hasDerivAt ht (integrable_const (1:ℝ)) h1' x
    exact h.congr_deriv (by
      have he : (fun y : ℝ => y*1) = id := by funext y; simp
      rw [he]
      rfl)
  apply (hD.log hZ.ne').congr_deriv
  change ((-x/t)*Z x+(1/t)*M x)/Z x = (M x/Z x-x)/t
  field_simp [hZ.ne',ht.ne']
  ring

theorem ambient_gaussian_score_hasDerivAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h1 : Integrable id μ) (h2 : Integrable (fun y => y^2) μ) (x : ℝ) :
    HasDerivAt (ambientGaussianScore μ t)
      (ambientGaussianVar μ t x/t^2-1/t) x := by
  let Z := ambientGaussianZ μ t
  let M := ambientGaussianMoment μ t id
  let N := ambientGaussianMoment μ t (fun y => y^2)
  have hZ : 0 < Z x := ambient_gaussian_normalizer_pos μ ht x
  have hZD : HasDerivAt Z ((-x/t)*Z x+(1/t)*M x) x := by
    have h1' : Integrable (fun y : ℝ => y*1) μ := by simpa only [mul_one] using
      (show Integrable (fun y : ℝ => y) μ from h1)
    have h := ambient_gaussian_moment_hasDerivAt ht (integrable_const (1:ℝ)) h1' x
    exact h.congr_deriv (by
      have he : (fun y : ℝ => y*1) = id := by funext y; simp
      rw [he]
      rfl)
  have hMD : HasDerivAt M ((-x/t)*M x+(1/t)*N x) x := by
    simpa only [id_eq, ← pow_two] using
      ambient_gaussian_moment_hasDerivAt ht h1 (by simpa only [id_eq, ← pow_two] using h2) x
  apply (((hMD.div hZD hZ.ne').fun_sub (hasDerivAt_id x)).div_const t).congr_deriv
  change ((((-x/t)*M x+(1/t)*N x)*Z x-M x*((-x/t)*Z x+(1/t)*M x))/(Z x)^2-1)/t =
    (N x/Z x-(M x/Z x)^2)/t^2-1/t
  field_simp [hZ.ne',ht.ne']
  ring

theorem ambient_gaussian_conditional_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h1 : Integrable id μ) (h2 : Integrable (fun y => y^2) μ) (x : ℝ) :
    let m := ambientGaussianMean μ t x
    let Z := ambientGaussianZ μ t x
    (∫ y, (y-m)^2*(ambientGaussianWeight t x y/Z) ∂μ) = ambientGaussianVar μ t x := by
  let m := ambientGaussianMean μ t x
  let Z := ambientGaussianZ μ t x
  let W := ambientGaussianWeight t x
  have hZ : 0 < Z := ambient_gaussian_normalizer_pos μ ht x
  have hI0 : Integrable W μ := by simpa only [one_mul] using
    ambient_gaussian_weighted_integrable ht (integrable_const (1:ℝ)) x
  have hI1 : Integrable (fun y => y*W y) μ := ambient_gaussian_weighted_integrable ht h1 x
  have hI2 : Integrable (fun y => y^2*W y) μ := ambient_gaussian_weighted_integrable ht h2 x
  have he : (∫ y, (y-m)^2*(W y/Z) ∂μ) =
      (1/Z)*∫ y, (y^2*W y+(-2*m)*(y*W y))+m^2*W y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  change (∫ y, (y-m)^2*(W y/Z) ∂μ) = _
  have hI12 : Integrable (fun y => y^2*W y+(-2*m)*(y*W y)) μ :=
    hI2.add (hI1.const_mul _)
  rw [he, integral_add hI12 (hI0.const_mul _),
    integral_add hI2 (hI1.const_mul _), integral_const_mul, integral_const_mul]
  have hZint : (∫ y, W y ∂μ) = Z := by
    simp only [Z, W, ambientGaussianZ, ambientGaussianMoment, one_mul]
  rw [hZint]
  change (1/Z)*(ambientGaussianMoment μ t (fun y => y^2) x +
      (-2*m)*ambientGaussianMoment μ t id x+m^2*Z) = _
  unfold ambientGaussianVar ambientGaussianMean m
  change (1/Z)*(ambientGaussianMoment μ t (fun y => y^2) x +
      (-2*(ambientGaussianMoment μ t id x/Z))*ambientGaussianMoment μ t id x+
      (ambientGaussianMoment μ t id x/Z)^2*Z) = _
  field_simp [show ambientGaussianZ μ t x ≠ 0 from hZ.ne']
  ring

theorem ambient_gaussian_variance_nonnegative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h1 : Integrable id μ) (h2 : Integrable (fun y => y^2) μ) (x : ℝ) :
    0 ≤ ambientGaussianVar μ t x := by
  rw [← ambient_gaussian_conditional_variance μ ht h1 h2 x]
  exact integral_nonneg (fun y => mul_nonneg (sq_nonneg _)
    (div_nonneg (ambient_gaussian_weight_bound ht x y).1.le
      (ambient_gaussian_normalizer_pos μ ht x).le))

end DiffusionLower.Revision20261203
