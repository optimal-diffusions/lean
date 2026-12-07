import SqrtDiffusion.Channel.PolynomialDifferentiation
import SqrtDiffusion.Channel.FisherDomination
import SqrtDiffusion.Channel.GaussianIsometry

/-! The fixed-original-data Gaussian noise field used in the manuscript.
Its Jacobian is the negative centered covariance; its Gaussian divergence is
the actual algebraic posterior time score. Derivative identifications use only
finite prior second moments. This module does not discharge the integrability
conditions of the classical isometry theorem. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorNoiseField (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (x g : E) : E :=
  Real.exp u • x - posteriorMean μ u (Real.exp u • x + g)
noncomputable def posteriorNoiseJacobian (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (x g : E) : E →L[ℝ] E := -posteriorCovariance μ u (Real.exp u • x + g)
lemma hasFDerivAt_posteriorNoiseField (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (x g : E) :
    HasFDerivAt (posteriorNoiseField μ u x) (posteriorNoiseJacobian μ u x g) g := by
  have hm := (hasFDerivAt_posteriorMean μ hμ u (Real.exp u • x + g)).comp g
    ((hasFDerivAt_id g).const_add (Real.exp u • x))
  have h := (hasFDerivAt_const (Real.exp u • x) g).sub hm
  convert h using 1
  · rfl
  · simp only [posteriorNoiseJacobian, ContinuousLinearMap.comp_id, zero_sub]

lemma differentiableAt_posteriorNoiseJacobian (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (x g : E) :
    DifferentiableAt ℝ (posteriorNoiseJacobian μ u x) g := by
  have h := (differentiableAt_posteriorCovariance μ hμ u (Real.exp u • x+g)).comp g
    ((differentiableAt_id).const_add (Real.exp u • x))
  exact h.neg

lemma gaussianDivergence_posteriorNoiseField (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (x g : E) :
    gaussianDivergence (posteriorNoiseField μ u x) (posteriorNoiseJacobian μ u x) g =
      posteriorTimeScore μ u (Real.exp u • x+g) x := by
  rw [posteriorTimeScore_eq_noise_inner]
  simp only [gaussianDivergence, posteriorNoiseField, posteriorNoiseJacobian, map_neg,
    sub_neg_eq_add, add_sub_cancel_left, posteriorFluctuation]

lemma posteriorNoiseJacobian_energy (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (x g : E) :
    operatorTrace ((posteriorNoiseJacobian μ u x g).comp (posteriorNoiseJacobian μ u x g)) =
      covarianceEnergy μ u (Real.exp u • x+g) := by
  simp only [posteriorNoiseJacobian, covarianceEnergy, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

end SqrtDiffusion.Channel
