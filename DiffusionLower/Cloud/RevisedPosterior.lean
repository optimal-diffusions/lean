import DiffusionLower.Cloud.FiniteEnergyPoincare
import DiffusionLower.Cloud.RevisedWords
import DiffusionLower.Dense.PosteriorGeometry

/-!
# Actual posterior for the revised public ball of radius sqrt d

This uses the existing radius-parametric conditioned-Gaussian analytic
bounds. The posterior likelihood is that of the actual revised reference
measure, not the earlier radius-three reference.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open OAI.LeanBlast.KLS
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud.Revised
variable {m : ℕ}

/-- The posterior of `Y ∼ ρ` given `Y + √t G = x`: the reference tilted by the
Gaussian log-likelihood, `the physical Gaussian likelihood`. -/
noncomputable def posterior (m : ℕ) (t : ℝ) (x : Euc m) : Measure (Euc m) :=
  (reference m).tilted (fun y => -‖x - y‖ ^ 2 / (2 * t))

private theorem exp_likelihood_eq {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    SqrtDiffusion.Channel.gaussianConstant (Fin m) * Real.exp (-‖y‖ ^ 2 / 2)
        * Real.exp (-‖x - y‖ ^ 2 / (2 * t))
      = (SqrtDiffusion.Channel.gaussianConstant (Fin m)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
        * Real.exp (-gaussPotential (postCenter t x) (postScale t) y) := by
  rw [mul_assoc, ← Real.exp_add, gauss_likelihood_square ht x y, Real.exp_add]
  ring

/-- The likelihood integral against the standard Gaussian, restricted to a set. -/
private theorem setIntegral_gaussian_exp {t : ℝ} (ht : 0 < t) (x : Euc m)
    {S : Set (Euc m)} (hS : MeasurableSet S) :
    (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂stdGaussian (Euc m))
      = (SqrtDiffusion.Channel.gaussianConstant (Fin m)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
        * ∫ y in S, Real.exp (-gaussPotential (postCenter t x) (postScale t) y) := by
  rw [← integral_indicator hS, SqrtDiffusion.Channel.integral_stdGaussian_density,
    ← integral_indicator hS, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with y
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
    exact exp_likelihood_eq ht x y
  · simp [Set.indicator_of_notMem hy]

/-- The likelihood integral against the reference, restricted to a set. -/
private theorem setIntegral_reference_exp {t : ℝ} (ht : 0 < t) (x : Euc m)
    {S : Set (Euc m)} (hS : MeasurableSet S) :
    (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ((stdGaussian (Euc m)) (publicBall m)).toReal⁻¹
        * ((SqrtDiffusion.Channel.gaussianConstant (Fin m)
            * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
          * ∫ y in publicBall m ∩ S,
              Real.exp (-gaussPotential (postCenter t x) (postScale t) y)) := by
  have hres : (reference m).restrict S
      = ((stdGaussian (Euc m)) (publicBall m))⁻¹
        • (stdGaussian (Euc m)).restrict (publicBall m ∩ S) := by
    rw [reference, ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict hS, Set.inter_comm]
  rw [← setIntegral_gaussian_exp ht x (measurableSet_publicBall m |>.inter hS)]
  rw [show (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂((reference m).restrict S) from rfl,
    hres, integral_smul_measure]
  simp [ENNReal.toReal_inv]

/-- The posterior's mass of a set, as a ratio of Gaussian ball integrals. -/
theorem posterior_apply {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m)
    {s : Set (Euc m)} (hs : MeasurableSet s) :
    posterior m t x s
      = ENNReal.ofReal
          ((∫ y in publicBall m ∩ s,
              Real.exp (-gaussPotential (postCenter t x) (postScale t) y))
            / ballWeight (postCenter t x) (postScale t) (Real.sqrt m)) := by
  have hball : publicBall m = closedBall (0 : Euc m) (Real.sqrt m) := rfl
  have hd : 0 < m := by omega
  let := isProbabilityMeasure_reference hd
  have hgA : (0 : ℝ) < ((stdGaussian (Euc m)) (publicBall m)).toReal :=
    ENNReal.toReal_pos (gaussian_publicBall_ne_zero hd) (measure_ne_top _ _)
  have hc1 : ((stdGaussian (Euc m)) (publicBall m)).toReal⁻¹ ≠ 0 := by positivity
  set D : ℝ := SqrtDiffusion.Channel.gaussianConstant (Fin m)
      * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))) with hD
  have hD0 : 0 < D := by
    rw [hD]
    have := SqrtDiffusion.Channel.gaussianConstant_pos (ι := Fin m)
    positivity
  rw [posterior, tilted_apply_eq_ofReal_integral _ s]
  rw [integral_div, setIntegral_reference_exp ht x hs]
  rw [show (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ∫ y in Set.univ, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m) by
    rw [Measure.restrict_univ]]
  rw [setIntegral_reference_exp ht x MeasurableSet.univ, Set.inter_univ]
  congr 1
  rw [ballWeight, ← hball, mul_div_mul_left _ _ hc1, mul_div_mul_left _ _ hD0.ne']


/-- Exact completion of the square on the unmodified revised public ball. -/
theorem posterior_eq_ballCond {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m) :
    posterior m t x = ballCond (postCenter t x) (postScale t) (Real.sqrt m) := by
  have hR : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  refine Measure.ext fun s hs => ?_
  rw [posterior_apply ht hm x hs, Cloud.ballCond_apply (postScale_pos ht) hR _ hs,
    show publicBall m = closedBall (0 : Euc m) (Real.sqrt m) from rfl]

theorem isProbabilityMeasure_posterior {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m) :
    IsProbabilityMeasure (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm x]
  exact isProbabilityMeasure_ballCond (postScale_pos ht)
    (Real.sqrt_pos.2 (by exact_mod_cast hm)) _

theorem physicalPosterior_eq_posterior {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Dense.PhysicalChannel.posterior (reference m) t x = posterior m t x := by
  unfold Dense.PhysicalChannel.posterior SqrtDiffusion.Channel.quadraticTilt posterior
  congr 1
  funext y
  rw [← smul_sub, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt ht.le]
  field_simp

/-- The genuine likelihood relative to the actual revised reference. -/
def likelihood (m : ℕ) (t : ℝ) (x y : Euc m) : ℝ :=
  gaussianKernel m t (x-y) / smoothedDensity (reference m) t x

theorem posterior_eq_withDensity {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m) :
    posterior m t x = (reference m).withDensity (fun y => ENNReal.ofReal (likelihood m t x y)) := by
  let := isProbabilityMeasure_reference (show 0 < m by omega)
  rw [← physicalPosterior_eq_posterior ht]
  exact Dense.PhysicalChannel.posterior_eq_withDensity (reference m) ht x

theorem memLp_reference (hm : 1 ≤ m) : MemLp id 2 (reference m) := by
  let := isProbabilityMeasure_reference (show 0 < m by omega)
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_reference_le m)

theorem variance_le_posterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m)
    {f : Euc m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ProbabilityTheory.variance f (posterior m t x) ≤
      (t / (1 + t)) * ∫ y, ‖gradient f y‖ ^ 2 ∂posterior m t x := by
  rw [posterior_eq_ballCond ht hm x, ← postScale_sq ht]
  exact Dense.mathlib_variance_le_ballCond_smooth (postScale_pos ht)
    (Real.sqrt_pos.2 (by exact_mod_cast hm)) _ hf

/-- The genuine revised posterior covariance bound of Lemma 2.4. -/
theorem covariance_le_posterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x v : Euc m) :
    ProbabilityTheory.variance (fun y => inner ℝ v y) (posterior m t x) ≤
      (t / (1 + t)) * ‖v‖ ^ 2 := by
  rw [posterior_eq_ballCond ht hm x, Dense.mathlib_variance_eq_KLS _ (by fun_prop)]
  have hR : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have h := Cloud.covariance_le_ballCond (postScale_pos ht) hR (Cloud.postCenter t x) v
  rwa [Cloud.postScale_sq ht] at h

/-- The source allows every differentiable finite-energy test, not only smooth tests. -/
theorem variance_le_posterior_differentiable (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {f : Euc m → ℝ} (hf : Differentiable ℝ f)
    (henergy : Integrable (fun y => ‖gradient f y‖^2) (posterior m t x)) :
    MemLp f 2 (posterior m t x) ∧
      ProbabilityTheory.variance f (posterior m t x) ≤
        (t/(1+t)) * ∫ y, ‖gradient f y‖^2 ∂posterior m t x := by
  let : NeZero m := ⟨by omega⟩
  rw [posterior_eq_ballCond ht hm x] at henergy ⊢
  rw [← postScale_sq ht]
  apply Cloud.variance_le_ballCond_differentiable (postScale_pos ht) ?_ (postCenter t x) hf henergy
  exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))

theorem referenceDensity_pos (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    0 < smoothedDensity (reference m) t x := by
  let := isProbabilityMeasure_reference (show 0 < m by omega)
  exact Dense.PhysicalChannel.smoothedDensity_pos (reference m) ht x

theorem likelihood_pos (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    0 < likelihood m t x y :=
  div_pos (gaussianKernel_pos ht _) (referenceDensity_pos hm ht x)

theorem continuous_likelihood (m : ℕ) (t : ℝ) (x : Euc m) :
    Continuous (likelihood m t x) := by unfold likelihood gaussianKernel; fun_prop

/-- The weight has mean exactly one under the same revised reference. -/
theorem integral_likelihood (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ∫ y, likelihood m t x y ∂reference m = 1 := by
  unfold likelihood
  rw [integral_div]
  change smoothedDensity (reference m) t x / _ = _
  exact div_self (referenceDensity_pos hm ht x).ne'

theorem integral_smul_likelihood_eq_posterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Euc m → F) :
    ∫ y, likelihood m t x y • f y ∂reference m = ∫ y, f y ∂posterior m t x := by
  rw [posterior_eq_withDensity ht hm,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_likelihood m t x).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp_rw [ENNReal.toReal_ofReal (likelihood_pos hm ht x _).le]

/-- Tweedie's identity for the exact Gaussian-smoothed physical reference. -/
theorem referenceScore_eq (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    exactScore (reference m) t x = t⁻¹ • ((∫ y, y ∂posterior m t x) - x) := by
  let := isProbabilityMeasure_reference (show 0 < m by omega)
  rw [Dense.PhysicalChannel.exactScore_eq (reference m) (memLp_reference hm) ht,
    Dense.PhysicalChannel.posteriorMean, physicalPosterior_eq_posterior ht]

end DiffusionLower.Cloud.Revised
