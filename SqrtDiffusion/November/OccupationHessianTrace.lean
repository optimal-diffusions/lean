import SqrtDiffusion.November.PointwiseOccupationStein
import SqrtDiffusion.November.CompactSpacetimeTest
import SqrtDiffusion.November.OccupationPotentialSmooth

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace ContDiff
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_gradient_direction (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (z e : E) :
    let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
    fderiv ℝ V (u,z) (0,e)= -⟪e,posteriorSteinVector π₀ u z⟫_ℝ-(ε⁻¹-1)*⟪e,noisierMeanOffset π₀ s u z⟫_ℝ := by
  intro V
  have hv : ContDiff ℝ 2 V := (occupation_contDiff_potential π₀ h₂ ε s).of_le (by simp)
  rw [←(dynkin_slice_derivatives V hv u z e 0).1]
  change fderiv ℝ (occupationPotential π₀ ε s u) z e=_
  rw [(occupationPotential_hasFDerivAt π₀ h₂ ε s u hs hε hprec z).fderiv,innerSL_apply_apply,
    inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_comm e (posteriorSteinVector π₀ u z),
    real_inner_comm e (noisierMeanOffset π₀ s u z)]

theorem occupation_hessian_coordinate (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (z e : E) :
    let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
    let C := posteriorCovariance π₀ u z
    let C' := posteriorCovariance π₀ (u+log s) (s • z)
    fderiv ℝ (fderiv ℝ V) (u,z) (0,e) (0,e) =
      -lineDeriv ℝ (fun y ↦ ⟪e,posteriorSteinVector π₀ u y⟫_ℝ) z e-(ε⁻¹-1)*(⟪e,C' e⟫_ℝ-⟪e,C e⟫_ℝ) := by
  intro V C C'
  let Z := fun t : ℝ ↦ z+t • e
  have z0 : Z 0=z := by simp [Z]
  have dz : HasDerivAt Z e 0 := by simpa [Z] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have dv := ((occupation_contDiff_potential π₀ h₂ ε s).fderiv_right (m := ∞) (by simp)).differentiable (by simp) (u,z)
  let b : ℝ × E := (0,e)
  have j : HasDerivAt (fun t ↦ (u,Z t)) b 0 := (hasDerivAt_const 0 u).prodMk dz
  have hv := (show HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (u,z)) (u,Z 0) by rw [z0];exact dv.hasFDerivAt).comp_hasDerivAt 0 j
  have ev := hv.clm_apply (hasDerivAt_const 0 b)
  have md := (hasFDerivAt_posteriorMean π₀ h₂ u (Z 0)).comp_hasDerivAt 0 dz
  have mt := (hasFDerivAt_posteriorMean π₀ h₂ (u+log s) (s • Z 0)).comp_hasDerivAt 0 (dz.const_smul s)
  rw [z0] at md mt
  have dm := (mt.const_smul s⁻¹).sub md
  change HasDerivAt (fun t ↦ noisierMeanOffset π₀ s u (Z t)) (s⁻¹ • (C' (s • e))-C e) 0 at dm
  rw [map_smul,←mul_smul,inv_mul_cancel₀ hs.ne',one_smul] at dm
  have off := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 dm
  have row := ev.neg.sub (off.const_mul (ε⁻¹-1))
  have eq (t : ℝ) : ⟪e,posteriorSteinVector π₀ u (Z t)⟫_ℝ =
      -(fderiv ℝ V (u,Z t) b)-(ε⁻¹-1)*⟪e,noisierMeanOffset π₀ s u (Z t)⟫_ℝ := by
    have h := occupation_gradient_direction π₀ h₂ ε s u hs hε hprec (Z t) e
    change fderiv ℝ V (u,Z t) b = _ at h
    linarith
  have d : HasDerivAt (fun t ↦ ⟪e,posteriorSteinVector π₀ u (Z t)⟫_ℝ)
      (-(fderiv ℝ (fderiv ℝ V) (u,z) b b)-(ε⁻¹-1)*(⟪e,C' e⟫_ℝ-⟪e,C e⟫_ℝ)) 0 := by
    rw [funext eq]
    simpa only [Function.comp_def,Pi.neg_def,Pi.sub_def,Pi.zero_apply,map_zero,add_zero,innerSL_apply_apply,inner_sub_right] using row
  have out : lineDeriv ℝ (fun y ↦ ⟪e,posteriorSteinVector π₀ u y⟫_ℝ) z e = _ := d.deriv
  change fderiv ℝ (fderiv ℝ V) (u,z) b b = _
  linarith

theorem occupation_hessian_trace (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (z : E) :
    let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
    let A := posteriorSteinVector π₀ u z
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let H' := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
    let e := EuclideanSpace.basisFun ι ℝ
    (∑ i, fderiv ℝ (fderiv ℝ V) (u,z) (0,e i) (0,e i)) =
      posteriorFisherInformation π₀ u z-H-covarianceEnergy π₀ u z-⟪z-posteriorMean π₀ u z,A⟫_ℝ-(ε⁻¹-1)*(H'-H) := by
  intro V A H H' e
  have tr (C : E →L[ℝ] E) : (∑ i, ⟪e i,C (e i)⟫_ℝ)=operatorTrace C :=
    (LinearMap.trace_eq_sum_inner C.toLinearMap e).symm
  have sten := physical_stein_pointwise π₀ h₂ u z
  simp_rw [show ∀ i, fderiv ℝ (fderiv ℝ V) (u,z) (0,e i) (0,e i)=_ from fun i ↦ occupation_hessian_coordinate π₀ h₂ ε s u hs hε hprec z (e i)]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,tr,tr]
  linarith

end SqrtDiffusion.November
