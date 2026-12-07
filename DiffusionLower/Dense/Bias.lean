import DiffusionLower.Dense.Fluctuation
import DiffusionLower.Dense.PosteriorGeometry
import DiffusionLower.Dense.PhysicalMoments
import SqrtDiffusion.Probability.MeanHellinger

/-!
# Actual dense suppression bias

The absolute constant is chosen from the proved derivative bound of the actual
information cutoff. Covariance, Poincare, centering, and physical noise moments
are proved suppliers for the literal constructed laws, not hypotheses.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

/-- A single absolute bound chosen from the actual finite-cutoff derivative proof. -/
noncomputable def suppressionDerivativeBound : ℝ :=
  Classical.choose exists_informationSuppression_gradient_bound

theorem suppressionDerivativeBound_nonneg : 0 ≤ suppressionDerivativeBound :=
  (Classical.choose_spec exists_informationSuppression_gradient_bound).1

/-- The source's absolute squared cutoff derivative constant. -/
noncomputable def biasConstant : ℝ := suppressionDerivativeBound^2

theorem biasConstant_nonneg : 0 ≤ biasConstant := sq_nonneg _

/-- Scalar covariance Cauchy--Schwarz, with genuine centered second moments. -/
theorem covariance_sq_le_variance_mul_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (ProbabilityTheory.covariance f g μ)^2 ≤
      ProbabilityTheory.variance f μ * ProbabilityTheory.variance g μ := by
  have h := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq μ
    (fun y => f y-∫ z, f z ∂μ) (fun y => g y-∫ z, g z ∂μ)
    (hf.sub (memLp_const _)) (hg.sub (memLp_const _))
  simpa only [ProbabilityTheory.covariance,
    ← variance_eq_integral hf.aemeasurable, ← variance_eq_integral hg.aemeasurable] using h

/-- The actual book mean is a posterior covariance in every fixed direction. -/
theorem inner_removedNumeratorMean_eq_covariance {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x v : Euc m) :
    inner ℝ v (removedNumeratorMean m K t x) =
      ProbabilityTheory.covariance (fun y => inner ℝ v y)
        (informationSuppression m K t x) (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  let P := PhysicalChannel.posterior (Cloud.reference m) t x
  let H := informationSuppression m K t x
  let a := referenceMean m t x
  have hY : MemLp (id : Euc m → Euc m) 2 P := memLp_id_referencePosterior hm t x
  have hH : MemLp H 2 P :=
    memLp_smooth_referencePosterior hm ht x (contDiff_informationSuppression hm K ht x)
  have hL : MemLp (fun y => inner ℝ v y) 2 P := hY.const_inner v
  have hHU : Integrable (fun y => H y • (y-a)) P :=
    (show MemLp (fun y => H y • (y-a)) 1 P from hH.smul (hY.sub (memLp_const a))).integrable
      (by norm_num)
  have hmean : (∫ y, inner ℝ v y ∂P) = inner ℝ v a := by
    change (∫ y, inner ℝ v (id y) ∂P) = _
    rw [integral_inner (hY.integrable (by norm_num))]
    rfl
  have hz : removedNumeratorMean m K t x = ∫ y, H y • (y-a) ∂P := by
    exact removedNumerator_mean_eq_posterior hm hK ht x
  rw [hz, ← integral_inner hHU, covariance_eq_sub hL hH, hmean]
  have hi1 : Integrable (fun y => H y*inner ℝ v y) P := hH.integrable_mul hL
  have hi2 : Integrable (fun y => H y*inner ℝ v a) P :=
    (hH.integrable (by norm_num)).mul_const _
  have he (y : Euc m) : inner ℝ v (H y • (y-a)) =
      H y*inner ℝ v y-H y*inner ℝ v a := by
    rw [inner_smul_right, inner_sub_right]
    ring
  simp_rw [he]
  rw [integral_sub hi1 hi2, integral_mul_const]
  congr 1
  · apply integral_congr_ae
    exact .of_forall (fun y => mul_comm _ _)
  · ring

/-- Actual Poincare control of the source information-suppression variance. -/
theorem variance_informationSuppression_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    variance (informationSuppression m K t x)
      (PhysicalChannel.posterior (Cloud.reference m) t x) ≤
      (t/(1+t))*(biasConstant*
        (∫ y, ‖x-y‖^2 ∂PhysicalChannel.posterior (Cloud.reference m) t x)/t^2) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  let P := PhysicalChannel.posterior (Cloud.reference m) t x
  have hnoise : Integrable (fun y : Euc m => ‖x-y‖^2) P :=
    (show MemLp (fun y : Euc m => x-y) 2 P from
      (memLp_const x).sub (memLp_id_referencePosterior hm t x)).integrable_norm_pow'
  have hgrad := integrable_gradient_sq_referencePosterior hm ht x
    (contDiff_informationSuppression hm K ht x)
  have hpoint (y : Euc m) : ‖gradient (informationSuppression m K t x) y‖^2 ≤
      biasConstant*‖x-y‖^2/t^2 :=
    (Classical.choose_spec exists_informationSuppression_gradient_bound).2 m hm K t hK ht x y
  have hi := integral_mono hgrad ((hnoise.const_mul biasConstant).div_const (t^2)) hpoint
  rw [integral_div, integral_const_mul] at hi
  apply (variance_le_referencePosterior hm ht x
    (contDiff_informationSuppression hm K ht x)).trans
  exact mul_le_mul_of_nonneg_left hi (by positivity)

/-- Every posterior covariance direction has the source's dimension-free bias bound. -/
theorem inner_removedNumeratorMean_sq_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x v : Euc m) :
    (inner ℝ v (removedNumeratorMean m K t x))^2 ≤
      biasConstant*‖v‖^2/(1+t)^2 *
        ∫ y, ‖x-y‖^2 ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  let P := PhysicalChannel.posterior (Cloud.reference m) t x
  have hY := memLp_id_referencePosterior hm t x
  have hH := memLp_smooth_referencePosterior hm ht x
    (contDiff_informationSuppression hm K ht x)
  have hCS := covariance_sq_le_variance_mul_variance P (hY.const_inner v) hH
  rw [inner_removedNumeratorMean_eq_covariance hm hK ht]
  apply hCS.trans
  have hnoise : 0 ≤ ∫ y, ‖x-y‖^2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
  apply (mul_le_mul (covariance_le_referencePosterior hm ht x v)
    (variance_informationSuppression_le hm hK ht x)
    (variance_nonneg _ _) (by positivity : 0 ≤ (t/(1+t))*‖v‖^2)).trans_eq
  field_simp

/-- Pointwise actual suppression bias, choosing a single unit direction rather
than summing directional bounds over the ambient dimension. -/
theorem norm_removedNumeratorMean_sq_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    ‖removedNumeratorMean m K t x‖^2 ≤ biasConstant/(1+t)^2 *
      ∫ y, ‖x-y‖^2 ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  let z := removedNumeratorMean m K t x
  have hnoise : 0 ≤ ∫ y, ‖x-y‖^2 ∂PhysicalChannel.posterior (Cloud.reference m) t x :=
    integral_nonneg (fun _ => sq_nonneg _)
  by_cases hz : z = 0
  · change ‖z‖^2 ≤ _
    rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (div_nonneg biasConstant_nonneg (sq_nonneg _)) hnoise
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let v := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn.ne']
    have hvz : inner ℝ v z = ‖z‖ := by
      dsimp [v]
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
    have h := inner_removedNumeratorMean_sq_le hm hK ht x v
    change (inner ℝ v z)^2 ≤ _ at h
    rw [hvz, hv, one_pow, mul_one] at h
    exact h

/-- Measurability of the literal book mean in the observation point. -/
theorem measurable_removedNumeratorMean (hm : 1 ≤ m) (K t : ℝ) :
    Measurable (removedNumeratorMean m K t) := by
  have := isProbabilityMeasure_bookLaw hm
  have h := (measurable_removedNumerator hm K).comp
    (show Measurable (fun p : Euc m × Book m => (p.2,(t,p.1))) from by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The actual squared bias has a genuine density-weighted integral. -/
theorem integrable_referenceDensity_mul_bias {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun x => referenceDensity m t x*‖removedNumeratorMean m K t x‖^2) volume := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hi := (PhysicalMoments.integrable_density_mul_posterior_noise_square
    (Cloud.reference m) ht).const_mul (biasConstant/(1+t)^2)
  apply hi.mono'
  · exact (((measurable_referenceDensity hm).comp
      (show Measurable (fun x : Euc m => (t,x)) from by fun_prop)).mul
      ((measurable_removedNumeratorMean hm K t).norm.pow_const 2)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (referenceDensity_pos hm ht x).le
      (sq_nonneg _))]
    have h := mul_le_mul_of_nonneg_left (norm_removedNumeratorMean_sq_le hm hK ht x)
      (referenceDensity_pos hm ht x).le
    simpa only [referenceDensity, mul_assoc, mul_left_comm, mul_comm] using h

/-- Integrated actual bias in `lem:dense-loss`, using the true physical noise
moment rather than a Gaussian reference substitution. -/
theorem integrated_bias_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    (∫ x, referenceDensity m t x*‖removedNumeratorMean m K t x‖^2 ∂volume) ≤
      biasConstant*(m : ℝ)*t/(1+t)^2 := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hi := (PhysicalMoments.integrable_density_mul_posterior_noise_square
    (Cloud.reference m) ht).const_mul (biasConstant/(1+t)^2)
  have hbound := integral_mono (integrable_referenceDensity_mul_bias hm hK ht) hi (fun x => by
    have h := mul_le_mul_of_nonneg_left (norm_removedNumeratorMean_sq_le hm hK ht x)
      (referenceDensity_pos hm ht x).le
    simpa only [referenceDensity, mul_assoc, mul_left_comm, mul_comm] using h)
  apply hbound.trans_eq
  rw [integral_const_mul, PhysicalMoments.integral_density_mul_posterior_noise_square
    (Cloud.reference m) ht]
  ring

end DiffusionLower.Dense
