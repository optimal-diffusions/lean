import SqrtDiffusion.November.PersistenceJacobiRow

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option backward.isDefEq.respectTransparency false in
theorem persistence_det_deriv_operator {J : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E}
    {S : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt J (A.comp (J t)) S t) :
    HasDerivWithinAt (fun r => (J r).toLinearMap.det) (operatorTrace A*(J t).toLinearMap.det) S t := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let L : (E →L[ℝ] E) →L[ℝ] (ι → ι → ℝ) :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have mat (T : E →L[ℝ] E) : L T = LinearMap.toMatrix b b T.toLinearMap := rfl
  have det (T : E →L[ℝ] E) : Matrix.det (L T)=T.toLinearMap.det := LinearMap.det_toMatrix b _
  have tr : Matrix.trace (L A)=operatorTrace A := (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm
  have h : HasDerivWithinAt (fun r => L (J r)) (L (A.comp (J t))) S t :=
    (L.hasFDerivAt (x:=J t)).comp_hasDerivWithinAt (f:=J) t hd
  have comp := LinearMap.toMatrix_comp b b b A.toLinearMap (J t).toLinearMap
  change L (A.comp (J t)) = _ at comp
  rw [comp] at h
  simpa only [Function.comp_apply,det,tr] using persistence_det_deriv_matrix (J:=fun r => L (J r)) (A:=L A) (t:=t) (S:=S) h

/-- The full-interval Liouville formula follows from the row derivative and an
integrating factor, including zero-length intervals and dimension zero. -/
theorem persistence_variation_det {H : ℝ} (hH : 0≤H) (A J : ℝ → E →L[ℝ] E)
    (ca : Continuous A) (init : J 0=ContinuousLinearMap.id ℝ E)
    (hd : ∀ t∈Icc 0 H, HasDerivWithinAt J ((A t).comp (J t)) (Icc 0 H) t)
    {v : ℝ} (hv : v∈Icc 0 H) :
    (J v).toLinearMap.det=exp (∫ t in 0..v,operatorTrace (A t)) := by
  let c := fun t => operatorTrace (A t)
  let I := fun v => ∫ t in 0..v,c t
  have cc : Continuous c := operatorTrace.continuous.comp ca
  have dI (v) : HasDerivAt I (c v) v := intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _)
    cc.aestronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
  let f := fun t => (J t).toLinearMap.det*exp (-(I t))
  have df (t) (ht : t∈Icc 0 H) : HasDerivWithinAt f 0 (Icc 0 H) t := by
    have d := (persistence_det_deriv_operator (hd t ht)).mul (dI t).neg.exp.hasDerivWithinAt
    convert d using 1
    dsimp [c]
    ring
  have bd := (convex_Icc 0 H).norm_image_sub_le_of_norm_hasDerivWithin_le df (C:=0)
    (fun _ _ => by simp) (left_mem_Icc.mpr hH) hv
  have eq := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using bd))
  have eq' : (J v).toLinearMap.det*exp (-(I v))=1 := by simpa [f,init,I] using eq
  rw [exp_neg,←div_eq_mul_inv] at eq'
  exact (div_eq_one_iff_eq (exp_pos _).ne').mp eq'

end SqrtDiffusion.November
