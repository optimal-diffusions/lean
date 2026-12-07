import SqrtDiffusion.Channel.GaussianDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def gaussianDivergence (U : E → E) (DU : E → E →L[ℝ] E) (z : E) : ℝ :=
  inner ℝ z (U z) - operatorTrace (DU z)
noncomputable def gaussianDivergenceDerivative (U : E → E) (DU : E → E →L[ℝ] E)
    (H : E → E →L[ℝ] E →L[ℝ] E) (z : E) : E →L[ℝ] ℝ :=
  innerSL ℝ (U z) + (innerSL ℝ z).comp (DU z) - operatorTrace.comp (H z)

omit [DecidableEq ι] in
lemma hasFDerivAt_gaussianDivergence {U : E → E} {DU : E → E →L[ℝ] E}
    {H : E → E →L[ℝ] E →L[ℝ] E} {z : E}
    (hU : HasFDerivAt U (DU z) z) (hDU : HasFDerivAt DU (H z) z) :
    HasFDerivAt (gaussianDivergence U DU) (gaussianDivergenceDerivative U DU H z) z := by
  have h := ((hasFDerivAt_id z).inner ℝ hU).sub (operatorTrace.hasFDerivAt.comp z hDU)
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp only [gaussianDivergenceDerivative, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq]
    rw [real_inner_comm (U z) v]
    ring

omit [DecidableEq ι] in
lemma gaussianDivergenceDerivative_apply_self (U : E → E) (DU : E → E →L[ℝ] E)
    (H : E → E →L[ℝ] E →L[ℝ] E) (z : E) :
    gaussianDivergenceDerivative U DU H z (U z) =
      ‖U z‖^2 + inner ℝ z (DU z (U z)) - operatorTrace (H z (U z)) := by
  simp only [gaussianDivergenceDerivative, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]

omit [DecidableEq ι] in
lemma integrable_stdGaussian_inner_id {V : E → E} (hV : MemLp V 2 (stdGaussian E)) :
    Integrable (fun z => inner ℝ z (V z)) (stdGaussian E) := by
  have hG : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  apply (hG.norm.integrable_mul hV.norm).mono' (hG.aestronglyMeasurable.inner (𝕜 := ℝ) hV.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun z => norm_inner_le_norm (𝕜 := ℝ) z (V z))

/-- A classical second-derivative version of the Gaussian divergence isometry.
Every derivative-product integrability obligation is explicit. This is not the
Sobolev closure theorem and is not yet specialized to the posterior field. -/
lemma stdGaussian_divergence_isometry_of_second_derivatives
    {U : E → E} {DU : E → E →L[ℝ] E} {H : E → E →L[ℝ] E →L[ℝ] E}
    (hU : ∀ z, HasFDerivAt U (DU z) z) (hDU : ∀ z, HasFDerivAt DU (H z) z)
    (hU2 : MemLp U 2 (stdGaussian E))
    (hAU2 : MemLp (fun z => gaussianDivergence U DU z • U z) 2 (stdGaussian E))
    (hDAU1 : Integrable (fun z => gaussianDivergence U DU z • DU z +
      (gaussianDivergenceDerivative U DU H z).smulRight (U z)) (stdGaussian E))
    (hAtrace : Integrable (fun z => gaussianDivergence U DU z * operatorTrace (DU z)) (stdGaussian E))
    (hW2 : MemLp (fun z => DU z (U z)) 2 (stdGaussian E))
    (hDW1 : Integrable (fun z => (DU z).comp (DU z) + (H z).flip (U z)) (stdGaussian E))
    (hH1 : Integrable (fun z => operatorTrace (H z (U z))) (stdGaussian E))
    (hT1 : Integrable (fun z => operatorTrace ((DU z).comp (DU z))) (stdGaussian E)) :
    (∫ z, gaussianDivergence U DU z ^ 2 ∂stdGaussian E) =
      (∫ z, ‖U z‖^2 ∂stdGaussian E) +
      ∫ z, operatorTrace ((DU z).comp (DU z)) ∂stdGaussian E := by
  have hHsym (z v : E) : (H z).flip v = H z v := by
    apply ContinuousLinearMap.ext
    intro w
    exact second_derivative_symmetric hU (hDU z) w v
  have hGW := integrable_stdGaussian_inner_id hW2
  have hUsq := hU2.integrable_norm_pow'
  have hpair : Integrable (fun z => gaussianDivergenceDerivative U DU H z (U z)) (stdGaussian E) := by
    have hh : Integrable (fun z => ‖U z‖^2 + inner ℝ z (DU z (U z)) -
        operatorTrace (H z (U z))) (stdGaussian E) := (hUsq.add hGW).sub hH1
    simpa only [gaussianDivergenceDerivative_apply_self] using hh
  have hfirst := stdGaussian_divergence_duality hU
    (fun z => hasFDerivAt_gaussianDivergence (hU z) (hDU z)) hAU2 hDAU1 hAtrace hpair
  have hsecond := stdGaussian_integral_inner_eq_trace_of_memLp
    (fun z => (hDU z).clm_apply (hU z)) hW2 hDW1
  simp only [map_add, hHsym] at hsecond
  rw [integral_add hT1 hH1] at hsecond
  have ha : (fun z => gaussianDivergence U DU z * (inner ℝ z (U z) - operatorTrace (DU z))) =
      (fun z => gaussianDivergence U DU z ^ 2) := by
    funext z
    rw [gaussianDivergence, pow_two]
  rw [ha] at hfirst
  simp_rw [gaussianDivergenceDerivative_apply_self] at hfirst
  have hsum : Integrable (fun z => ‖U z‖^2 + inner ℝ z (DU z (U z))) (stdGaussian E) := hUsq.add hGW
  rw [integral_sub hsum hH1, integral_add hUsq hGW] at hfirst
  linarith

end SqrtDiffusion.Channel
