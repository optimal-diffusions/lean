import SqrtDiffusion.Oracle.Queries
import SqrtDiffusion.Posterior.ChannelEulerCovariance
import SqrtDiffusion.Posterior.GaussianLikelihoodPrecision

/-!
# Actual later-query Gaussian likelihood

The anchor is an arbitrary fixed computed vector. The exact score is evaluated
at the query built from that same vector, without replacing it by an exact
anchor. Actual posterior integrability is inherited from the channel adapter.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def estimateLikelihoodExponent (u a : ℝ) (x anchor g y : E) : ℝ :=
  a * ⟪anchor - Channel.posteriorMean prior u x, Channel.posteriorFluctuation prior u x y⟫ +
    Real.sqrt a * ⟪g, Channel.posteriorFluctuation prior u x y⟫ -
      a * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2 / 2

def exactEstimateAtAnchor (u a : ℝ) (x anchor g : E) : E :=
  (queryScale a)⁻¹ • Channel.posteriorMean prior (u + Real.log (queryScale a))
    (estimateQuery a x anchor g)

/-- Euler offset reproducing the actual query, including the anchor offset. -/
def likelihoodDisplacement (a : ℝ) (r β0 g : E) : E :=
  ((queryScale a)⁻¹ - 1) • r + (a * (queryScale a)⁻¹) • β0 +
    (Real.sqrt a * (queryScale a)⁻¹) • g

lemma channelEulerPoint_estimate (u a : ℝ) (ha : 0 < a) (x anchor g : E) :
    Posterior.channelEulerPoint prior u (Real.log (queryScale a)) x
      (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
        (anchor - Channel.posteriorMean prior u x) g) = estimateQuery a x anchor g := by
  have hb := (queryScale_pos ha).ne'
  have hc : a * (queryScale a)⁻¹ = queryScale a - (queryScale a)⁻¹ := by
    apply (mul_right_cancel₀ hb)
    rw [mul_assoc, inv_mul_cancel₀ hb, mul_one, sub_mul, inv_mul_cancel₀ hb, ← pow_two,
      queryScale_sq ha]
    ring
  unfold Posterior.channelEulerPoint likelihoodDisplacement estimateQuery
  rw [Real.exp_log (queryScale_pos ha), hc]
  simp only [smul_add, smul_sub, sub_smul, smul_smul]
  rw [mul_comm (queryScale a)⁻¹ a, hc]
  module

lemma channelEulerTiltExponent_estimate (u a : ℝ) (ha : 0 < a) (x anchor g y : E) :
    Posterior.channelEulerTiltExponent prior u (Real.log (queryScale a)) x
      (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
        (anchor - Channel.posteriorMean prior u x) g) y =
      estimateLikelihoodExponent prior u a x anchor g y := by
  unfold Posterior.channelEulerTiltExponent Posterior.channelEulerExponent
  rw [Real.exp_log (queryScale_pos ha), queryScale_sq ha]
  simp only [likelihoodDisplacement, estimateLikelihoodExponent, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [(queryScale_pos ha).ne']
  ring

lemma posterior_estimate_eq_tilted (u a : ℝ) (ha : 0 < a) (x anchor g : E) :
    Channel.posterior prior (u + Real.log (queryScale a)) (estimateQuery a x anchor g) =
      (Channel.posterior prior u x).tilted (estimateLikelihoodExponent prior u a x anchor g) := by
  have h := Posterior.posterior_channelEuler_eq_tilted prior u (Real.log (queryScale a)) x
    (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
      (anchor - Channel.posteriorMean prior u x) g)
  rw [channelEulerPoint_estimate prior u a ha] at h
  have he := funext (fun y => channelEulerTiltExponent_estimate prior u a ha x anchor g y)
  rw [he] at h
  exact h

lemma integrable_exp_estimateLikelihoodExponent (u a : ℝ) (ha : 0 < a) (x anchor g : E) :
    Integrable (fun y => Real.exp (estimateLikelihoodExponent prior u a x anchor g y))
      (Channel.posterior prior u x) := by
  have h := Posterior.integrable_exp_channelEulerTiltExponent prior u (Real.log (queryScale a)) x
    (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
      (anchor - Channel.posteriorMean prior u x) g)
  simpa only [channelEulerTiltExponent_estimate prior u a ha] using h

lemma integrable_estimateLikelihood_fluctuation (u a : ℝ) (ha : 0 < a) (x anchor g : E) :
    Integrable (fun y => Real.exp (estimateLikelihoodExponent prior u a x anchor g y) •
      Channel.posteriorFluctuation prior u x y) (Channel.posterior prior u x) := by
  have h := Posterior.integrable_channelEuler_weighted_fluctuation prior u (Real.log (queryScale a)) x
    (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
      (anchor - Channel.posteriorMean prior u x) g)
  simpa only [channelEulerTiltExponent_estimate prior u a ha] using h

lemma estimateLikelihood_weight_eq (u a : ℝ) (ha : 0 < a) (x anchor g y : E) :
    Real.exp (estimateLikelihoodExponent prior u a x anchor g y) =
      Real.exp (a * ⟪anchor - Channel.posteriorMean prior u x, Channel.posteriorFluctuation prior u x y⟫) *
        Posterior.gaussianExponential (Real.sqrt a) g (Channel.posteriorFluctuation prior u x y) := by
  unfold Posterior.gaussianExponential estimateLikelihoodExponent
  rw [← Real.exp_add, Real.sq_sqrt ha.le,
    real_inner_comm (Channel.posteriorFluctuation prior u x y) g]
  congr 1
  ring

lemma exactEstimateAtAnchor_sub_eq_gaussianTiltMean (u a : ℝ) (ha : 0 < a)
    (x anchor g : E) :
    exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x =
      Posterior.gaussianTiltMean (Channel.posterior prior u x) a (Real.sqrt a)
        (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) g := by
  have h := Posterior.posteriorMean_channelEuler prior u (Real.log (queryScale a)) x
    (likelihoodDisplacement a (x - Channel.posteriorMean prior u x)
      (anchor - Channel.posteriorMean prior u x) g)
  rw [channelEulerPoint_estimate prior u a ha, Real.exp_log (queryScale_pos ha)] at h
  unfold exactEstimateAtAnchor
  rw [h, smul_smul, inv_mul_cancel₀ (queryScale_pos ha).ne', one_smul, add_sub_cancel_left]
  unfold Posterior.channelEulerTiltMean Posterior.gaussianTiltMean Posterior.gaussianTiltPartition
    Posterior.gaussianWeightedNumerator
  simp_rw [channelEulerTiltExponent_estimate prior u a ha, estimateLikelihood_weight_eq prior u a ha]

/-- Genuine fixed-anchor likelihood bound with the actual posterior covariance. -/
lemma exactEstimateAtAnchor_memLp_bound (u a p c₁ K R : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c₁ ≤ R ^ 2)
    (x anchor : E) (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤ R)
    (hexp : Integrable (fun y => Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    MemLp (fun g => exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x)
      (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (fun g => exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x)
      (ENNReal.ofReal p) (stdGaussian E) ≤
      ENNReal.ofReal (32 * (1 + 1 / c₁) * Real.sqrt (a * p) *
        (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
          Real.exp (-c₁ * R ^ 2 / 8))) := by
  have h := Posterior.gaussianTiltMean_unbounded_likelihood_precision a p c₁ K R ha hp hc hK1 hR
    hsmall hcut (anchor - Channel.posteriorMean prior u x) hanchor (Channel.posteriorFluctuation prior u x)
    (by unfold Channel.posteriorFluctuation; fun_prop)
    (Channel.integral_posteriorFluctuation prior u x) hexp hK
  have he : Posterior.gaussianTiltMean (Channel.posterior prior u x) a (Real.sqrt a)
      (anchor - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x) =
      fun g => exactEstimateAtAnchor prior u a x anchor g - Channel.posteriorMean prior u x :=
    funext (fun g => (exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha x anchor g).symm)
  rw [he] at h
  rw [← Posterior.channelCovarianceMatrix_eq_secondMomentMatrix] at h
  exact h

end
end SqrtDiffusion.Oracle
