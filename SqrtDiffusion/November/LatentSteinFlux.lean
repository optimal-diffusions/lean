import SqrtDiffusion.Channel.CovarianceThirdMoment
import SqrtDiffusion.Channel.JointPolynomialSmooth
import SqrtDiffusion.November.JointSpatialStein

open MeasureTheory Real
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- One unnormalized coordinate of q A at a fixed prior draw. Its prior
average is the marginal flux, up to the Gaussian normalizing constant. -/
def latentSteinFlux (prior : Measure E) [IsFiniteMeasure prior] (u : ℝ) (e x z : E) : ℝ :=
  quadraticWeight (exp u) z x*⟪e,posteriorFluctuation prior u z x⟫_ℝ*
    posteriorTimeScore prior u z x

/-- Spatial smoothness of the actual Gaussian posterior covariance follows
by identifying it with the derivative of the smooth posterior mean. -/
theorem contDiff_spatial_covariance (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) : ContDiff ℝ ∞ (posteriorCovariance prior u) := by
  have hm : ContDiff ℝ ∞ (posteriorMean prior u) :=
    (contDiff_posteriorMean_joint prior).comp (contDiff_const.prodMk contDiff_id)
  have h := hm.fderiv_right (m := ∞) (by simp)
  rwa [show fderiv ℝ (posteriorMean prior u) = posteriorCovariance prior u from funext (fderiv_posteriorMean prior h₂ u)] at h

theorem contDiff_latentSteinFlux (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (e x : E) :
    ContDiff ℝ 1 (latentSteinFlux prior u e x) := by
  have hm : ContDiff ℝ 1 (posteriorMean prior u) :=
    ((contDiff_posteriorMean_joint prior).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hU : ContDiff ℝ 1 (fun z ↦ posteriorFluctuation prior u z x) :=
    contDiff_const.sub hm
  have hH : ContDiff ℝ 1 (fun z ↦ operatorTrace (posteriorCovariance prior u z)) :=
    operatorTrace.contDiff.comp ((contDiff_spatial_covariance prior h₂ u).of_le (by simp))
  have hζ := ((contDiff_id.sub hm).inner ℝ hU).sub ((hU.norm_sq ℝ).sub hH)
  have hk : ContDiff ℝ 1 (fun z : E ↦ quadraticWeight (exp u) z x) := by
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const 2).exp
  exact (hk.mul (contDiff_const.inner ℝ hU)).mul hζ

/-- The directional derivative of the fixed-latent flux along its own
coordinate, before averaging or taking a spatial cutoff. -/
theorem latentSteinFlux_derivative (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z e x : E) :
    let C := posteriorCovariance prior u z
    let H := fun y ↦ operatorTrace (posteriorCovariance prior u y)
    let U := posteriorFluctuation prior u z x
    let r := z-posteriorMean prior u z
    let ζ := posteriorTimeScore prior u z x
    fderiv ℝ (latentSteinFlux prior u e x) z e = quadraticWeight (exp u) z x *
      (-⟪r-U,e⟫_ℝ*⟪e,U⟫_ℝ*ζ-⟪e,C e⟫_ℝ*ζ+
        ⟪e,U⟫_ℝ*(⟪e,U⟫_ℝ+⟪C e,U⟫_ℝ-⟪r,C e⟫_ℝ+fderiv ℝ H z e)) := by
  intro C H U r ζ
  let path := fun t : ℝ ↦ z+t • e
  have hm : HasDerivAt (fun t ↦ posteriorMean prior u (path t)) (C e) 0 :=
    (hasFDerivAt_posteriorMean prior h₂ u z).hasLineDerivAt e
  have hu : HasDerivAt (fun t ↦ posteriorFluctuation prior u (path t) x) (-C e) 0 := by
    simpa only [zero_sub,Pi.sub_def,posteriorFluctuation] using (hasDerivAt_const (0:ℝ) (exp u • x)).sub hm
  have hd : HasDerivAt path e 0 := (hasFDerivAt_id z).hasLineDerivAt e
  have hr := hd.sub hm
  have Hs : DifferentiableAt ℝ H z :=
    (operatorTrace (ι := ι)).differentiableAt.comp z ((contDiff_spatial_covariance prior h₂ u).differentiable (by simp) z)
  have hH : HasDerivAt (fun t ↦ H (path t)) (fderiv ℝ H z e) 0 :=
    Hs.hasFDerivAt.hasLineDerivAt e
  have hscore := (hr.inner ℝ hu).sub (hu.norm_sq.sub hH)
  have he := (hasDerivAt_const (0:ℝ) e).inner ℝ hu
  have hk := (hasFDerivAt_quadraticWeight (exp u) z x).hasLineDerivAt e
  change HasDerivAt (fun t ↦ quadraticWeight (exp u) (path t) x) _ 0 at hk
  have hf := (hk.mul he).mul hscore
  have eq := hf.deriv
  change lineDeriv ℝ (latentSteinFlux prior u e x) z e = _ at eq
  rw [((contDiff_latentSteinFlux prior h₂ u e x).differentiable one_ne_zero z).lineDeriv_eq_fderiv] at eq
  rw [eq]
  simp only [path,zero_smul,add_zero,smul_apply,smul_eq_mul,innerSL_apply_apply,
    inner_neg_right,inner_sub_left,inner_zero_left]
  dsimp [U,C,r,ζ,H,posteriorFluctuation,posteriorTimeScore]
  simp only [zero_smul,add_zero,inner_sub_left,inner_sub_right,real_inner_comm (posteriorCovariance prior u z e)]
  ring

end SqrtDiffusion.November
