import SqrtDiffusion.November.FrozenOccupationSpeedDirection

open MeasureTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def occupationDirectionalObservable (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z x : E) : ℝ :=
  let U := posteriorFluctuation π₀ u z x
  ⟪U,posteriorCovariance π₀ u z U⟫_ℝ / sqrt (covarianceEnergy π₀ u z)

theorem occupation_speed_posterior_derivative (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (z v : E) :
    occupationSpeedDirection π₀ u z v =
      ∫ x, ⟪v,posteriorFluctuation π₀ u z x⟫_ℝ*occupationDirectionalObservable π₀ u z x ∂posterior π₀ u z := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  let C := posteriorCovariance π₀ u z
  let U := posteriorFluctuation π₀ u z
  let ν := posterior π₀ u z
  let g := sqrt (covarianceEnergy π₀ u z)
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := ∑ i, (innerSL ℝ (C (e i))).comp (ContinuousLinearMap.apply ℝ E (e i))
  have applyL (B : E →L[ℝ] E) : L B=∑ i, ⟪C (e i),B (e i)⟫_ℝ := by simp [L]
  let K := fun x ↦ ⟪U x,v⟫_ℝ • rankBilinear (U x) (U x)
  have dk : fderiv ℝ (posteriorCovariance π₀ u) z v=∫ x, K x ∂ν := by
    rw [(hasFDerivAt_posteriorCovariance_centered π₀ h₂ u z).fderiv,
      ContinuousLinearMap.integral_apply (integrable_posterior_third_rank π₀ u z)]
    rfl
  have evalK (x : E) : L (K x)=⟪v,U x⟫_ℝ*⟪U x,C (U x)⟫_ℝ := by
    rw [applyL]
    simp only [K,smul_apply,rankBilinear_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,real_inner_smul_right,←mul_assoc]
    simp_rw [mul_assoc,←Finset.mul_sum]
    simp_rw [show ∀ i, ⟪C (e i),U x⟫_ℝ=⟪e i,C (U x)⟫_ℝ from fun i ↦ posteriorCovariance_symmetric π₀ u z _ _]
    rw [e.sum_inner_mul_inner,real_inner_comm (U x) v]
  change (∑ i, ⟪C (e i),fderiv ℝ (posteriorCovariance π₀ u) z v (e i)⟫_ℝ)/g=_
  rw [←applyL,dk,←L.integral_comp_comm (integrable_fluctuation_inner_smul_rank π₀ u z v),←integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [evalK]
  change _=⟪v,U x⟫_ℝ*(⟪U x,C (U x)⟫_ℝ/g)
  ring

theorem occupation_observable_L2 (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) :
    MemLp (occupationDirectionalObservable π₀ u z) 2 (posterior π₀ u z) := by
  let C := posteriorCovariance π₀ u z
  let U := posteriorFluctuation π₀ u z
  let g := sqrt (covarianceEnergy π₀ u z)
  have : ENNReal.HolderTriple 4 4 2 := ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h4 : MemLp U 4 (posterior π₀ u z) := memLp_posteriorFluctuation π₀ u z 4
  have c4 : MemLp (fun x ↦ C (U x)) 4 (posterior π₀ u z) := C.comp_memLp' h4
  have h : MemLp (fun x ↦ ⟪U x,C (U x)⟫_ℝ) 2 (posterior π₀ u z) :=
    (h4.norm.mul c4.norm : MemLp _ 2 _).mono' (h4.aestronglyMeasurable.inner c4.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_inner_le_norm _ _)
  change MemLp (fun x ↦ ⟪U x,C (U x)⟫_ℝ/g) 2 _
  simpa only [div_eq_mul_inv] using h.mul_const g⁻¹

theorem occupation_speed_cauchy_schwarz (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (z v : E) :
    (occupationSpeedDirection π₀ u z v)^2 ≤ ⟪posteriorCovariance π₀ u z v,v⟫_ℝ*
      (∫ x, (occupationDirectionalObservable π₀ u z x)^2 ∂posterior π₀ u z) := by
  let ν := posterior π₀ u z
  let U := posteriorFluctuation π₀ u z
  let f := fun x ↦ ⟪v,U x⟫_ℝ
  let B := occupationDirectionalObservable π₀ u z
  have hf : MemLp f 2 ν := (memLp_posteriorFluctuation π₀ u z 2).const_inner v
  have hg := occupation_observable_L2 π₀ u z
  have rep {l k : E → ℝ} (il : MemLp l 2 ν) (ik : MemLp k 2 ν) :
      ⟪il.toLp l,ik.toLp k⟫_ℝ = ∫ x, l x*k x ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [il.coeFn_toLp,ik.coeFn_toLp] with x hl hk
    rw [hl,hk,Real.inner_apply]
  have cs := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp B)
  rw [rep hf hg,rep hf hf,rep hg hg] at cs
  rw [occupation_speed_posterior_derivative π₀ h₂,posteriorCovariance_inner_eq_integral π₀ u z h₂]
  simpa only [pow_two,f,U,B,ν,posteriorFluctuation] using cs

end SqrtDiffusion.November
