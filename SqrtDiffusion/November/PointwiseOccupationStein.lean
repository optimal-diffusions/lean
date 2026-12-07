import SqrtDiffusion.November.PhysicalSteinCovector
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Differentiate the prior-averaged Gaussian flux. The compact bound is uniform
over the entire prior, including for the directional derivative. -/
theorem density_flux_directional_derivative (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z v : E) :
    let D := fun x ↦ fderiv ℝ (latentSteinFlux prior u v x) z v
    Integrable D prior ∧ HasLineDerivAt ℝ
      (fun y ↦ normalizer prior u y*posteriorSteinCoordinate prior u y v) (∫ x, D x ∂prior) z v := by
  intro D
  let Z := fun t : ℝ ↦ z+t • v
  have dZ t : HasDerivAt Z v t := by
    change HasDerivAt (fun a : ℝ ↦ z+a • v) v t
    apply HasDerivAt.const_add
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have cZ : Continuous Z := continuous_iff_continuousAt.mpr fun t ↦ (dZ t).continuousAt
  let I := Icc (-1 : ℝ) 1
  obtain ⟨M,_,hM⟩ := latentSteinFlux_compact_bound prior h₂ u v (Z '' I) (isCompact_Icc.image cZ)
  let F := fun t x ↦ latentSteinFlux prior u v x (Z t)
  let dF := fun t x ↦ fderiv ℝ (latentSteinFlux prior u v x) (Z t) v
  obtain ⟨cf,cd⟩ := latentSteinFlux_joint_continuous prior h₂ u v
  have mF t : AEStronglyMeasurable (F t) prior := (cf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have mD t : AEStronglyMeasurable (dF t) prior := (cd.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hi : Integrable (F 0) prior := (integrable_const M).mono' (mF 0) (ae_of_all _ fun x ↦
    (hM _ ⟨0,by norm_num [I],rfl⟩ x).1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prior) (F := F) (F' := dF)
    (s := I) (x₀ := 0) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall mF) hi (mD 0)
    (ae_of_all _ fun x t ht ↦ (hM _ ⟨t,ht,rfl⟩ x).2) (integrable_const M)
    (ae_of_all _ fun x t _ ↦ ((contDiff_latentSteinFlux prior h₂ u v x).differentiable one_ne_zero
      (Z t)).hasFDerivAt.comp_hasDerivAt t (dZ t))
  have d : dF 0 = D := by funext x; simp [dF,D,Z]
  have eq t : (∫ x, F t x ∂prior) = normalizer prior u (Z t)*posteriorSteinCoordinate prior u (Z t) v :=
    integral_latentSteinFlux prior u (Z t) v
  simpa only [HasLineDerivAt,eq,d,Z] using h

/-- The second displayed identity of eq. occupation-stein, pointwise at every
observation of the actual channel. The divergence is a sum of directional
derivatives of the physical vector's coordinates in the standard ONB. -/
theorem physical_stein_pointwise (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (z : E) :
    let e := EuclideanSpace.basisFun ι ℝ
    ⟪z-posteriorMean prior u z,posteriorSteinVector prior u z⟫_ℝ -
      (∑ i, lineDeriv ℝ (fun y ↦ ⟪e i,posteriorSteinVector prior u y⟫_ℝ) z (e i)) =
      posteriorFisherInformation prior u z-operatorTrace (posteriorCovariance prior u z)-
        covarianceEnergy prior u z := by
  classical
  intro e
  let N := normalizer prior u
  let A := posteriorSteinVector prior u
  let r := z-posteriorMean prior u z
  let D := fun i x ↦ fderiv ℝ (latentSteinFlux prior u (e i) x) z (e i)
  let d := fun i ↦ lineDeriv ℝ (fun y ↦ ⟪e i,A y⟫_ℝ) z (e i)
  have pos : 0 < N z := normalizer_pos prior u z
  have row i : (∫ x, D i x ∂prior) = N z*(d i-⟪r,e i⟫_ℝ*⟪e i,A z⟫_ℝ) := by
    let Z := fun t : ℝ ↦ z+t • e i
    let a := fun t ↦ ⟪e i,A (Z t)⟫_ℝ
    let n := fun t ↦ N (Z t)
    have hn : HasDerivAt n (-(N z*⟪r,e i⟫_ℝ)) 0 := by
      have H := (hasFDerivAt_normalizer prior h₂ u z).hasLineDerivAt (e i)
      simpa only [HasLineDerivAt,N,n,r,Z,←neg_sub z (posteriorMean prior u z),innerSL_apply_apply,
        smul_apply,smul_eq_mul,inner_neg_left,mul_neg] using H
    have hna : HasDerivAt (fun t ↦ n t*a t) (∫ x, D i x ∂prior) 0 := by
      have H := (density_flux_directional_derivative prior h₂ u z (e i)).2
      simpa only [HasLineDerivAt,posteriorSteinCoordinate_eq_inner,n,a,A,N,Z,D] using H
    have hn0 t : n t ≠ 0 := (normalizer_pos prior u (Z t)).ne'
    have quot := hna.div hn (hn0 0)
    have eq t : n t*a t/n t = a t := mul_div_cancel_left₀ (a t) (hn0 t)
    rw [show (fun t ↦ n t*a t) / n = a from funext eq] at quot
    have da : deriv a 0 = d i := rfl
    have dv := quot.deriv
    rw [da] at dv
    have e0 : a 0 = ⟪e i,A z⟫_ℝ := by simp [a,Z]
    have n0 : n 0 = N z := by simp [n,Z]
    rw [e0,n0] at dv
    field_simp [pos.ne'] at dv
    linarith only [dv]
  have h := gaussian_posterior_stein_divergence prior h₂ u z e
  rw [integral_finsetSum _ (fun i _ ↦ (density_flux_directional_derivative prior h₂ u z (e i)).1)] at h
  change (∑ i, ∫ x, D i x ∂prior) = _ at h
  simp_rw [row] at h
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,e.sum_inner_mul_inner] at h
  rw [←covarianceEnergy_eq_sum_norm_sq prior u z] at h
  have eq := mul_left_cancel₀ pos.ne' h
  change ⟪r,A z⟫_ℝ - (∑ i, d i) = _
  linarith only [eq]

end SqrtDiffusion.November
