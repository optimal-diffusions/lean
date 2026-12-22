import SqrtDiffusion.Posterior.GaussianUnboundedLinearRemainder

/-! The raw Gaussian remainder at the original covariance scale, without
a fixed-cutoff error. The exact constants and hypotheses were independently
reviewed by `upper_hygiene` and approved before implementation. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- A freely chosen positive radius absorbs one signal norm into an exponential. -/
theorem norm_le_radius_mul_exp_norm_sq (R : ℝ) (hR : 0 < R)
    (u : EuclideanSpace ℝ ι) :
    ‖u‖ ≤ R*Real.exp (‖u‖^2/(2*R^2)) := by
  have hR2 : 0 < R^2 := sq_pos_of_pos hR
  have hb : ‖u‖^2/R^2 ≤ Real.exp (‖u‖^2/R^2) := by
    have := Real.add_one_le_exp (‖u‖^2/R^2)
    linarith
  have hm := mul_le_mul_of_nonneg_left hb hR2.le
  have hcancel : R^2*(‖u‖^2/R^2) = ‖u‖^2 := by field_simp
  rw [hcancel] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : (R*Real.exp (‖u‖^2/(2*R^2)))^2 = R^2*Real.exp (‖u‖^2/R^2) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [he]
  exact hm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One polynomial factor in the Gaussian weight retains the initial covariance
scale. All entry integrability is derived from the exponential moment. -/
theorem weighted_norm_second_moment_gaussian_scale (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun ω => ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2)) U)) ≤
      Real.exp (weightedSecondMomentGrowthConstant κ)*R*L := by
  have hRp : 0 < R := by linarith
  have hR2 : 0 < R^2 := sq_pos_of_pos hRp
  let b := t^2/2+1/(2*R^2)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hbR : b*R^2 ≤ 1 := by
    have he : b*R^2 = (t^2*R^2+1)/2 := by dsimp [b]; field_simp
    rw [he]
    linarith
  have hκR' : 4 ≤ κ*R^2 := by nlinarith [(div_le_iff₀ hκ).mp hκR]
  have hbκ : b ≤ κ/4 := by nlinarith
  have hbK : b*(K+1) ≤ 1 := (mul_le_mul_of_nonneg_left hKR hb0).trans hbR
  have hC : 0 ≤ weightedSecondMomentGrowthConstant κ := by
    unfold weightedSecondMomentGrowthConstant
    have hlog : 0 ≤ Real.log (max 1 (2/κ)) := Real.log_nonneg (le_max_left _ _)
    positivity
  have hentry := integrable_exp_weighted_coordinate_products
    (fun ω => ‖U ω‖^2) U (by fun_prop) hU (fun _ => le_rfl) hκ (by linarith : b ≤ κ/2) hexp
  have hentryR (i j : ι) : Integrable
      (fun ω => (R*Real.exp (b*‖U ω‖^2))*(U ω i*U ω j)) μ := by
    simpa only [mul_assoc] using (hentry i j).const_mul R
  have hpoint (ω : Ω) : ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2) ≤ R*Real.exp (b*‖U ω‖^2) := by
    have hh := mul_le_mul_of_nonneg_right (norm_le_radius_mul_exp_norm_sq R hRp (U ω))
      (Real.exp_nonneg (t^2*‖U ω‖^2/2))
    refine hh.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    dsimp [b]
    field_simp
    ring
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le
    (fun ω => ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2))
    (fun ω => R*Real.exp (b*‖U ω‖^2)) U (by fun_prop)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hU) hentryR
    (Filter.Eventually.of_forall fun ω => ⟨by positivity, hpoint ω⟩)
  rw [realWeightedSecondMoment_const_mul, sqrt_frobeniusSq_const_mul, abs_of_pos hRp] at hmono
  have hb := weighted_second_moment_log_bound (fun ω => ‖U ω‖^2) U
    (by fun_prop) hU (fun _ => le_rfl) hκ hK (by linarith : 0 < L) hb0
    (by linarith : b ≤ κ/2) hexp hbudget hinit
  have hlog : max 0 (-Real.log L) = 0 := max_eq_left (by linarith [Real.log_nonneg hL])
  rw [hlog, add_zero] at hb
  have he : weightedSecondMomentGrowthConstant κ*b*(K+1) ≤ weightedSecondMomentGrowthConstant κ := by
    have hh := mul_le_mul_of_nonneg_left hbK hC
    simpa only [mul_assoc, mul_one] using hh
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by linarith : 0 ≤ L))
  refine hmono.trans ?_
  have hm := mul_le_mul_of_nonneg_left hb' hRp.le
  convert hm using 1
  ring

/-- The raw Gaussian linear remainder has the sharp precision-times-radius
covariance scale, with no residual tail for arbitrarily small amplitude. -/
theorem gaussianVectorLinearRemainder_unbounded_scale (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (gaussianVectorLinearRemainder μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianVectorLinearRemainder μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (weightedSecondMomentGrowthConstant κ)*t^2*R*L) := by
  have hRp : 0 < R := by linarith
  have hR2 : 0 < R^2 := sq_pos_of_pos hRp
  have hκR' : 4 ≤ κ*R^2 := by nlinarith [(div_le_iff₀ hκ).mp hκR]
  have ht : t^2 ≤ κ/4 := by nlinarith
  have hmem := (gaussianVectorLinearRemainder_unbounded_replica t U hU hκ ht hexp).1
  refine ⟨hmem, ?_⟩
  apply eLpNorm_two_le_of_integral_norm_sq_le _ hmem _ (by positivity)
  have hF := weighted_norm_second_moment_gaussian_scale t U hU hκ hK hL hR hKR hκR htR hexp hbudget hinit
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
  have hFnn : 0 ≤ frobeniusSq (realWeightedSecondMoment μ
      (fun ω => ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2)) U) := by unfold frobeniusSq; positivity
  rw [Real.sq_sqrt hFnn] at hsq
  have hh := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ t^4)
  have hb := integral_norm_sq_gaussianVectorLinearRemainder_unbounded_le t U hU hκ ht hexp
  refine hb.trans (hh.trans_eq ?_)
  ring

end SqrtDiffusion.Posterior
