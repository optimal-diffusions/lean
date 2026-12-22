import SqrtDiffusion.Oracle.EstimateLikelihood
import SqrtDiffusion.CurrentUpper.ObservationComposition

/-! The literal posterior tilt and normalized mean shift for weak extra
observations, including zero relative precision and the source exponential scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Observation
open SqrtDiffusion.Channel SqrtDiffusion.Oracle SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem exactEstimateAtAnchor_zero (u : ℝ) (x proxy g : E) :
    exactEstimateAtAnchor prior u 0 x proxy g=posteriorMean prior u x := by
  simp [exactEstimateAtAnchor,estimateQuery,queryScale]

theorem estimateLikelihood_normalizer_zero (u : ℝ) (x proxy g : E) :
    (∫ y,Real.exp (estimateLikelihoodExponent prior u 0 x proxy g y) ∂posterior prior u x)=1 := by
  simp [estimateLikelihoodExponent]

theorem gaussianTiltMean_posterior_zero (u : ℝ) (x proxy g : E) :
    gaussianTiltMean (posterior prior u x) 0 0 (proxy-posteriorMean prior u x)
      (posteriorFluctuation prior u x) g=0 := by
  simp [gaussianTiltMean,gaussianTiltPartition,gaussianWeightedNumerator,gaussianExponential,
    integral_posteriorFluctuation]

theorem posterior_estimate_eq_tilted_nonneg (u a : ℝ) (ha : 0≤a) (x proxy g : E) :
    posterior prior (u+Real.log (queryScale a)) (estimateQuery a x proxy g)=
      (posterior prior u x).tilted (estimateLikelihoodExponent prior u a x proxy g) := by
  rcases eq_or_lt_of_le ha with hz | hpos
  · subst a
    have he : estimateLikelihoodExponent prior u 0 x proxy g=(fun _ => 0) := by
      funext y
      simp [estimateLikelihoodExponent]
    simp [estimateQuery,queryScale,he]
  · exact posterior_estimate_eq_tilted prior u a hpos x proxy g

theorem normalized_mean_shift (u a : ℝ) (ha : 0≤a) (x proxy g : E) :
    (queryScale a)⁻¹ • posteriorMean prior (u+Real.log (queryScale a)) (estimateQuery a x proxy g)-
      posteriorMean prior u x=
      gaussianTiltMean (posterior prior u x) a (Real.sqrt a)
        (proxy-posteriorMean prior u x) (posteriorFluctuation prior u x) g := by
  rcases eq_or_lt_of_le ha with hz | hpos
  · subst a
    change exactEstimateAtAnchor prior u 0 x proxy g-posteriorMean prior u x=_
    rw [exactEstimateAtAnchor_zero,sub_self,Real.sqrt_zero,gaussianTiltMean_posterior_zero]
  · exact exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a hpos x proxy g

omit [Fintype ι] in
theorem relativePrecision_nonneg {s u : ℝ} (hsu : s≤u) : 0≤Real.exp (2*(u-s))-1 := by
  have H:=Real.one_le_exp_iff.mpr (show 0≤2*(u-s) by linarith)
  linarith

omit [Fintype ι] in
theorem queryScale_exponential (s u : ℝ) :
    queryScale (Real.exp (2*(u-s))-1)=Real.exp (u-s) := by
  unfold queryScale
  rw [show 1+(Real.exp (2*(u-s))-1)=Real.exp (2*(u-s)) by ring]
  rw [show 2*(u-s)=(u-s)+(u-s) by ring,Real.exp_add]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

omit [Fintype ι] in
theorem later_time_exponential (s u : ℝ) :
    s+Real.log (queryScale (Real.exp (2*(u-s))-1))=u := by
  rw [queryScale_exponential,Real.log_exp]
  ring

theorem posterior_extraObservation (s u : ℝ) (hsu : s≤u) (x proxy g : E) :
    posterior prior u (estimateQuery (Real.exp (2*(u-s))-1) x proxy g)=
      (posterior prior s x).tilted
        (estimateLikelihoodExponent prior s (Real.exp (2*(u-s))-1) x proxy g) := by
  simpa only [later_time_exponential] using
    posterior_estimate_eq_tilted_nonneg prior s _ (relativePrecision_nonneg hsu) x proxy g

end SqrtDiffusion.CurrentMatching.Observation
