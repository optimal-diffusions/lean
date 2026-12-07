import SqrtDiffusion.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.Probability.EntropyDistance
import SqrtDiffusion.Probability.KernelHellinger
import SqrtDiffusion.Channel.IntegratedEnergy

/-! # Actual Euler posterior entropy before the initial virtual tests

The source starting law is the actual `q_s`. Retained measures are never
normalized. The entropy loss is their missing mass, including zero mass.
-/

noncomputable section
set_option quotPrecheck false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Complexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual logarithmic density distortion, including the Euler Jacobian. -/
def eulerDensityLogRatio (s τ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (Channel.outputDensity prior s z /
    (Channel.outputDensity prior (s+τ) (Posterior.eulerMap prior s τ z) *
      (Posterior.eulerJacobian prior s τ z).det))

/-- The finite forward KL between the starting posterior and its Euler posterior. -/
def eulerPosteriorKL (s τ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s+τ) (Posterior.eulerMap prior s τ z))).toReal

theorem eulerPosteriorKL_add_densityLogRatio (s τ : ℝ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ ι) :
    eulerPosteriorKL prior s τ z + eulerDensityLogRatio prior s τ z =
      (Real.exp τ ^ 2-1)/2 * Matrix.trace (Posterior.channelCovMat prior s z) -
        Real.log (Posterior.eulerJacobian prior s τ z).det := by
  let N := ∫ y, Real.exp (Posterior.channelEulerTiltExponent prior s τ z 0 y)
    ∂Channel.posterior prior s z
  have hN : 0 < N := (Real.exp_pos _).trans_le
    (Posterior.exp_neg_trace_le_integral_exp_channelEulerTiltExponent prior s τ z 0)
  have ht : s+τ-s=τ := by ring
  have hd : Posterior.channelPosteriorPairDisplacement prior s (s+τ) z
      (Posterior.eulerMap prior s τ z) = 0 := by
    unfold Posterior.channelPosteriorPairDisplacement Posterior.eulerMap
    rw [ht]
    abel
  have hk := Posterior.toReal_klDiv_posterior_pair prior s (s+τ) z
    (Posterior.eulerMap prior s τ z)
  rw [ht, hd, (Posterior.integral_channelEulerTiltExponent prior s τ z 0).2] at hk
  have hq := Posterior.outputDensity_channelEulerPoint prior s τ z 0
  rw [Posterior.channelEulerPoint_zero_eq_eulerMap] at hq
  simp at hq
  have hdet := Oracle.eulerJacobian_det_pos prior s τ hτ z
  have hl : eulerDensityLogRatio prior s τ z = -Real.log N -
      Real.log (Posterior.eulerJacobian prior s τ z).det := by
    unfold eulerDensityLogRatio
    rw [Real.log_div (Channel.outputDensity_pos prior s z).ne'
      (mul_pos (Channel.outputDensity_pos prior (s+τ) _) hdet).ne',
      Real.log_mul (Channel.outputDensity_pos prior (s+τ) _).ne' hdet.ne', hq,
      Real.log_mul (Channel.outputDensity_pos prior s z).ne' hN.ne']
    ring
  rw [hl]
  change (klDiv _ _).toReal + _ = _
  rw [hk]
  change -(-(Real.exp τ ^ 2-1)/2 * Matrix.trace (Posterior.channelCovMat prior s z)) +
    Real.log N + _ = _
  ring

theorem eulerPosteriorKL_add_densityLogRatio_le (s τ : ℝ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ ι) :
    eulerPosteriorKL prior s τ z + eulerDensityLogRatio prior s τ z ≤
      (Real.exp τ-1)^2/2 * (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) := by
  rw [eulerPosteriorKL_add_densityLogRatio prior s τ hτ z]
  have hc : 0 ≤ Real.exp τ-1 := sub_nonneg.mpr (Real.one_le_exp hτ)
  have hA := (Posterior.channelCovMat_posSemidef prior s z).smul hc
  have hl := Posterior.log_det_one_add_ge_of_posSemidef hA
  rw [Matrix.trace_smul, Posterior.frobeniusSq_smul, smul_eq_mul] at hl
  rw [Posterior.det_eulerJacobian]
  nlinarith

theorem measurable_eulerJacobianDet (s τ : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ ι => (Posterior.eulerJacobian prior s τ z).det) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι =>
      (1 : Matrix ι ι ℝ) + (Real.exp τ-1) • Posterior.channelCovMat prior s z) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_const.add ((Tests.measurable_historyChannelCovarianceEntry prior
      (fun _ => s) id measurable_const measurable_id i j).const_mul _)
  have hh := (continuous_id.matrix_det).measurable.comp hm
  simpa only [Posterior.det_eulerJacobian, Function.comp_def, id_eq] using hh

theorem measurable_eulerDensityLogRatio (hprior : MemLp id 2 prior) (s τ : ℝ) :
    Measurable (eulerDensityLogRatio prior s τ) := by
  have hqs : Measurable (Channel.outputDensity prior s) := by
    simpa only [Function.comp_def, id_eq] using (Channel.measurable_outputDensity prior).comp
      ((measurable_const (a := s)).prodMk (measurable_id (α := EuclideanSpace ℝ ι)))
  have hqu : Measurable (fun z => Channel.outputDensity prior (s+τ) (Posterior.eulerMap prior s τ z)) := by
    simpa only [Function.comp_def] using (Channel.measurable_outputDensity prior).comp
      ((measurable_const (a := s+τ)).prodMk (Posterior.measurable_eulerMap prior hprior s τ))
  exact (hqs.div (hqu.mul (measurable_eulerJacobianDet prior s τ))).log

/-- Change of variables identifies the inverse-density exponential exactly.
This pays at most one unit of mass, without normalizing the retained input. -/
theorem lintegral_exp_neg_eulerDensityLogRatio (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) :
    (∫⁻ z in S, ENNReal.ofReal (Real.exp (-eulerDensityLogRatio prior s τ z))
      ∂Channel.outputLaw prior s) =
      Channel.outputLaw prior (s+τ) (Posterior.eulerMap prior s τ '' S) := by
  have hder : ∀ z ∈ S, HasFDerivWithinAt (Posterior.eulerMap prior s τ)
      (Posterior.eulerJacobian prior s τ z) S z :=
    fun z _ => (Posterior.hasFDerivAt_eulerMap prior hprior s τ z).hasFDerivWithinAt
  have hinj := (Posterior.injective_eulerMap prior hprior s τ hτ).injOn (s := S)
  have himage := measurable_image_of_fderivWithin hS hder hinj
  have hqs : Measurable (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal (Channel.outputDensity prior s z)) :=
    ((Channel.measurable_outputDensity prior).comp ((measurable_const (a := s)).prodMk measurable_id)).ennreal_ofReal
  have he : Measurable (fun z => ENNReal.ofReal (Real.exp (-eulerDensityLogRatio prior s τ z))) := by
    simpa only [Pi.neg_apply] using (measurable_eulerDensityLogRatio prior hprior s τ).neg.exp.ennreal_ofReal
  rw [Channel.outputLaw_eq_withDensity prior s,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hqs he hS,
    Channel.outputLaw_eq_withDensity prior (s+τ), withDensity_apply _ himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hder hinj]
  apply setLIntegral_congr_fun hS
  intro z _
  have hqs := Channel.outputDensity_pos prior s z
  have hqu := Channel.outputDensity_pos prior (s+τ) (Posterior.eulerMap prior s τ z)
  have hd := Oracle.eulerJacobian_det_pos prior s τ hτ z
  have he : Real.exp (-eulerDensityLogRatio prior s τ z) =
      (Channel.outputDensity prior (s+τ) (Posterior.eulerMap prior s τ z) *
        (Posterior.eulerJacobian prior s τ z).det) / Channel.outputDensity prior s z := by
    unfold eulerDensityLogRatio
    rw [Real.exp_neg, Real.exp_log (div_pos hqs (mul_pos hqu hd)), inv_div]
  dsimp only [Pi.mul_apply]
  rw [he, abs_of_pos hd, ← ENNReal.ofReal_mul hqs.le, ← ENNReal.ofReal_mul hd.le]
  congr 1
  field_simp

theorem integrable_exp_neg_eulerDensityLogRatio (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) :
    IntegrableOn (fun z => Real.exp (-eulerDensityLogRatio prior s τ z)) S
      (Channel.outputLaw prior s) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_eulerDensityLogRatio prior hprior s τ).neg.exp.aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)).mp
  simp only [Pi.neg_apply]
  rw [lintegral_exp_neg_eulerDensityLogRatio prior hprior s τ hτ hS]
  exact measure_ne_top _ _

/-- The negative part is controlled by the genuine inverse density exponential;
the positive part is controlled by the original Euler distortion budget. -/
theorem integrable_eulerDensityLogRatio (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ S, eulerDensityLogRatio prior s τ z ≤ B) :
    IntegrableOn (eulerDensityLogRatio prior s τ) S (Channel.outputLaw prior s) := by
  have hi := (integrable_const B).add
    (integrable_exp_neg_eulerDensityLogRatio prior hprior s τ hτ hS)
  apply hi.mono' (measurable_eulerDensityLogRatio prior hprior s τ).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem hS] with z hz
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  rcases le_total 0 (eulerDensityLogRatio prior s τ z) with hn | hn
  · rw [abs_of_nonneg hn]
    exact (hB z hz).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos hn]
    have he := Real.add_one_le_exp (-eulerDensityLogRatio prior s τ z)
    linarith

/-- Gibbs' lower bound in its unnormalized missing-mass form. Its integrability
is proved above from change of variables; the zero-mass case needs no division. -/
theorem integral_eulerDensityLogRatio_ge_mass_sub_one (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ S, eulerDensityLogRatio prior s τ z ≤ B) :
    (Channel.outputLaw prior s).real S - 1 ≤
      ∫ z in S, eulerDensityLogRatio prior s τ z ∂Channel.outputLaw prior s := by
  have hi := integrable_eulerDensityLogRatio prior hprior s τ hτ hS hB0 hB
  have he := integrable_exp_neg_eulerDensityLogRatio prior hprior s τ hτ hS
  have hmass : (∫ z in S, Real.exp (-eulerDensityLogRatio prior s τ z)
      ∂Channel.outputLaw prior s) ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (show (∫⁻ z in S, ENNReal.ofReal (Real.exp (-eulerDensityLogRatio prior s τ z))
        ∂Channel.outputLaw prior s) ≤ 1 from
        (lintegral_exp_neg_eulerDensityLogRatio prior hprior s τ hτ hS).le.trans prob_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal he (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun z => (Real.exp_pos _).le), ENNReal.toReal_one] at h
    exact h
  have hm := integral_mono ((integrable_const (1 : ℝ)).sub he) hi (fun z => by
    have hh := Real.add_one_le_exp (-eulerDensityLogRatio prior s τ z)
    dsimp
    linarith)
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (integrable_const 1) he, integral_const] at hm
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hm
  change (Channel.outputLaw prior s S).toReal - 1 ≤ _
  linarith

theorem frobeniusSq_channelCovMat_eq_covarianceEnergy (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Posterior.frobeniusSq (Posterior.channelCovMat prior s z) =
      Channel.covarianceEnergy prior s z := by
  rw [← Posterior.clmFrobeniusSq_posteriorCovariance,
    Posterior.clmFrobeniusSq_eq_sum, Channel.covarianceEnergy_eq_sum_norm_sq]
  simp only [EuclideanSpace.basisFun_apply]

/-- The actual integrable pointwise error in the Euler entropy calculation. -/
def eulerEntropyRemainder (s τ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (Real.exp τ-1)^2/2 * (Channel.operatorTrace (Channel.posteriorCovariance prior s z) +
    Channel.covarianceEnergy prior s z)

omit [DecidableEq ι] in
theorem eulerEntropyRemainder_nonneg (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ eulerEntropyRemainder prior s τ z := by
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (add_nonneg (Channel.trace_posteriorCovariance_nonneg prior s z)
      (Channel.covarianceEnergy_nonneg prior s z))

omit [DecidableEq ι] in
theorem integrable_eulerEntropyRemainder (s τ : ℝ) :
    Integrable (eulerEntropyRemainder prior s τ) (Channel.outputLaw prior s) :=
  ((Channel.integrable_trace_posteriorCovariance prior s).add
    (Channel.integrable_covarianceEnergy prior s)).const_mul _

omit [DecidableEq ι] in
theorem integral_eulerEntropyRemainder (s τ : ℝ) :
    (∫ z, eulerEntropyRemainder prior s τ z ∂Channel.outputLaw prior s) =
      (Real.exp τ-1)^2/2 * (Channel.averagedCovarianceTrace prior s +
        Channel.averagedCovarianceEnergy prior s) := by
  unfold eulerEntropyRemainder
  rw [integral_const_mul, integral_add (Channel.integrable_trace_posteriorCovariance prior s)
    (Channel.integrable_covarianceEnergy prior s)]
  rfl

theorem eulerPosteriorKL_add_densityLogRatio_le_remainder (s τ : ℝ) (hτ : 0 ≤ τ)
    (z : EuclideanSpace ℝ ι) :
    eulerPosteriorKL prior s τ z + eulerDensityLogRatio prior s τ z ≤
      eulerEntropyRemainder prior s τ z := by
  have hh := eulerPosteriorKL_add_densityLogRatio_le prior s τ hτ z
  rwa [Posterior.trace_channelCovMat, frobeniusSq_channelCovMat_eq_covarianceEnergy] at hh

theorem measurable_eulerPosteriorKL (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ) :
    Measurable (eulerPosteriorKL prior s τ) := by
  have htr : Measurable (fun z : EuclideanSpace ℝ ι => Matrix.trace (Posterior.channelCovMat prior s z)) :=
    Finset.measurable_sum _ fun i _ => Tests.measurable_historyChannelCovarianceEntry prior
      (fun _ => s) id measurable_const measurable_id i i
  have heq : eulerPosteriorKL prior s τ = fun z =>
      (Real.exp τ^2-1)/2 * Matrix.trace (Posterior.channelCovMat prior s z) -
      Real.log (Posterior.eulerJacobian prior s τ z).det - eulerDensityLogRatio prior s τ z := by
    funext z
    have hh := eulerPosteriorKL_add_densityLogRatio prior s τ hτ z
    linarith
  rw [heq]
  exact ((htr.const_mul _).sub (measurable_eulerJacobianDet prior s τ).log).sub
    (measurable_eulerDensityLogRatio prior hprior s τ)

theorem integrable_eulerPosteriorKL (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ S, eulerDensityLogRatio prior s τ z ≤ B) :
    IntegrableOn (eulerPosteriorKL prior s τ) S (Channel.outputLaw prior s) := by
  have hi := (integrable_eulerEntropyRemainder prior s τ).integrableOn.sub
    (integrable_eulerDensityLogRatio prior hprior s τ hτ hS hB0 hB)
  apply hi.mono' (measurable_eulerPosteriorKL prior hprior s τ hτ).aestronglyMeasurable.restrict
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eulerPosteriorKL prior s τ z from ENNReal.toReal_nonneg)]
  have hh := eulerPosteriorKL_add_densityLogRatio_le_remainder prior s τ hτ z
  dsimp only [Pi.sub_apply]
  linarith

/-- The averaged posterior KL has the genuine missing-mass loss. -/
theorem integral_eulerPosteriorKL_le (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ S, eulerDensityLogRatio prior s τ z ≤ B) :
    (∫ z in S, eulerPosteriorKL prior s τ z ∂Channel.outputLaw prior s) ≤
      (Real.exp τ-1)^2/2 * (Channel.averagedCovarianceTrace prior s +
        Channel.averagedCovarianceEnergy prior s) + (Channel.outputLaw prior s).real Sᶜ := by
  have hi := integrable_eulerPosteriorKL prior hprior s τ hτ hS hB0 hB
  have hl := integrable_eulerDensityLogRatio prior hprior s τ hτ hS hB0 hB
  have hm := integral_mono (hi.add hl) (integrable_eulerEntropyRemainder prior s τ).integrableOn
    (fun z => eulerPosteriorKL_add_densityLogRatio_le_remainder prior s τ hτ z)
  simp only [Pi.add_apply] at hm
  rw [integral_add hi hl] at hm
  have hg := setIntegral_le_integral (s := S) (integrable_eulerEntropyRemainder prior s τ)
    (Filter.Eventually.of_forall (eulerEntropyRemainder_nonneg prior s τ))
  rw [integral_eulerEntropyRemainder] at hg
  have hlow := integral_eulerDensityLogRatio_ge_mass_sub_one prior hprior s τ hτ hS hB0 hB
  have hcomp := measureReal_add_measureReal_compl (μ := Channel.outputLaw prior s) hS
  rw [probReal_univ] at hcomp
  linarith

/-- Both posteriors depend on the same actual starting point. -/
def eulerPosteriorHellinger (s τ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  squaredHellinger (Channel.posterior prior s z)
    (Channel.posterior prior (s+τ) (Posterior.eulerMap prior s τ z))

omit [DecidableEq ι] in
theorem measurable_eulerPosteriorHellinger (hprior : MemLp id 2 prior) (s τ : ℝ) :
    Measurable (eulerPosteriorHellinger prior s τ) := by
  let κ := (Channel.posteriorKernel prior).comap (fun z : EuclideanSpace ℝ ι => (s,z))
    (measurable_const.prodMk measurable_id)
  let η := (Channel.posteriorKernel prior).comap
    (fun z => (s+τ,Posterior.eulerMap prior s τ z))
    (measurable_const.prodMk (Posterior.measurable_eulerMap prior hprior s τ))
  exact measurable_squaredHellinger_kernel κ η

omit [DecidableEq ι] in
theorem integrable_eulerPosteriorHellinger (hprior : MemLp id 2 prior) (s τ : ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    Integrable (eulerPosteriorHellinger prior s τ) μ := by
  apply Integrable.of_bound (measurable_eulerPosteriorHellinger prior hprior s τ).aestronglyMeasurable 2
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eulerPosteriorHellinger prior s τ z from squaredHellinger_nonneg _ _)]
  exact squaredHellinger_le_two _ _

/-- The initial Hellinger gate is paid for before using small Hellinger to
control the posterior mean or either centered likelihood variance. -/
theorem eulerPosteriorHellinger_gate_le (hprior : MemLp id 2 prior)
    (s τ : ℝ) (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ S, eulerDensityLogRatio prior s τ z ≤ B) :
    (Channel.outputLaw prior s).real {z | z ∉ S ∨ (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} ≤
      (Real.exp τ-1)^2 * (Channel.averagedCovarianceTrace prior s +
        Channel.averagedCovarianceEnergy prior s) + 3*(Channel.outputLaw prior s).real Sᶜ := by
  have hi := integrable_eulerPosteriorHellinger prior hprior s τ ((Channel.outputLaw prior s).restrict S)
  have hk := integrable_eulerPosteriorKL prior hprior s τ hτ hS hB0 hB
  have hI := integral_mono hi hk (fun z =>
    squaredHellinger_le_toReal_klDiv _ _ (Posterior.klDiv_posterior_pair_ne_top prior s (s+τ) z _))
  have hb := integral_eulerPosteriorKL_le prior hprior s τ hτ hS hB0 hB
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z => squaredHellinger_nonneg
      (Channel.posterior prior s z) (Channel.posterior prior (s+τ) (Posterior.eulerMap prior s τ z)))
    hi (1/2 : ℝ)
  have hsub : ((Channel.outputLaw prior s).restrict S).real
      {z | (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} ≤
    ((Channel.outputLaw prior s).restrict S).real
      {z | (1/2 : ℝ) ≤ eulerPosteriorHellinger prior s τ z} :=
    measureReal_mono (fun z (hz : (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z) => hz.le)
  have hbad : MeasurableSet {z | (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} :=
    measurableSet_lt measurable_const (measurable_eulerPosteriorHellinger prior hprior s τ)
  have hunion : {z | z ∉ S ∨ (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} =
      Sᶜ ∪ ({z | (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} ∩ S) := by
    ext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hunion]
  have hu := measureReal_union_le (μ := Channel.outputLaw prior s) Sᶜ
    ({z | (1/2 : ℝ) < eulerPosteriorHellinger prior s τ z} ∩ S)
  rw [← measureReal_restrict_apply hbad] at hu
  change (1/2 : ℝ) * ((Channel.outputLaw prior s).restrict S).real
    {z | (1/2 : ℝ) ≤ eulerPosteriorHellinger prior s τ z} ≤
    ∫ z in S, eulerPosteriorHellinger prior s τ z ∂Channel.outputLaw prior s at hm
  linarith

/-- Original source certificates supply the distortion budget; no desired
image law, entropy integrability, or posterior accuracy is an input. -/
theorem eulerStartGood_entropy_and_gate (hprior : MemLp id 2 prior)
    (s h D L : ℝ) (hh : 0 ≤ h) (hD : 0 ≤ D) :
    let S := Algorithm.Execution.eulerStartGood prior s D L
    IntegrableOn (eulerDensityLogRatio prior s (3*h)) S (Channel.outputLaw prior s) ∧
    IntegrableOn (eulerPosteriorKL prior s (3*h)) S (Channel.outputLaw prior s) ∧
    (∫ z in S, eulerPosteriorKL prior s (3*h) z ∂Channel.outputLaw prior s) ≤
      (Real.exp (3*h)-1)^2/2 * (Channel.averagedCovarianceTrace prior s +
        Channel.averagedCovarianceEnergy prior s) + (Channel.outputLaw prior s).real Sᶜ ∧
    (Channel.outputLaw prior s).real {z | z ∉ S ∨ (1/2 : ℝ) < eulerPosteriorHellinger prior s (3*h) z} ≤
      (Real.exp (3*h)-1)^2 * (Channel.averagedCovarianceTrace prior s +
        Channel.averagedCovarianceEnergy prior s) + 3*(Channel.outputLaw prior s).real Sᶜ ∧
    ((Channel.outputLaw prior s).restrict S).map (Posterior.eulerMap prior s (3*h)) ≤
      ENNReal.ofReal (Real.exp (Algorithm.Execution.eulerNominalBudget h D L)) •
        Channel.outputLaw prior (s+3*h) := by
  dsimp only
  have ht : 0 ≤ 3*h := by positivity
  have hS := Algorithm.Execution.measurableSet_eulerStartGood prior s D L
  have hB0 : 0 ≤ Algorithm.Execution.eulerNominalBudget h D L := by
    unfold Algorithm.Execution.eulerNominalBudget
    positivity
  have hb : ∀ z ∈ Algorithm.Execution.eulerStartGood prior s D L,
      (Real.exp (3*h)-1)^2/2 * (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤
      Algorithm.Execution.eulerNominalBudget h D L := by
    intro z hz
    apply mul_le_mul_of_nonneg_left
      (add_le_add (Algorithm.Execution.posteriorTrace_le_of_nominalMoment prior hz.1)
        (Algorithm.Execution.eulerStartGood_frobeniusSq prior hz))
      (div_nonneg (sq_nonneg _) (by norm_num))
  have hB : ∀ z ∈ Algorithm.Execution.eulerStartGood prior s D L,
      eulerDensityLogRatio prior s (3*h) z ≤ Algorithm.Execution.eulerNominalBudget h D L := by
    intro z hz
    exact (Posterior.log_outputDensity_div_le_eulerMap prior s (3*h) ht z).trans (hb z hz)
  exact ⟨integrable_eulerDensityLogRatio prior hprior s (3*h) ht hS hB0 hB,
    integrable_eulerPosteriorKL prior hprior s (3*h) ht hS hB0 hB,
    integral_eulerPosteriorKL_le prior hprior s (3*h) ht hS hB0 hB,
    eulerPosteriorHellinger_gate_le prior hprior s (3*h) ht hS hB0 hB,
    Oracle.eulerMap_pushforward_le prior hprior s (3*h) ht hS le_rfl hb⟩

end SqrtDiffusion.Complexity
