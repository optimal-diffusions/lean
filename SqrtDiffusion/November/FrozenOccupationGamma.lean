import SqrtDiffusion.November.FrozenOccupationObservable

open MeasureTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem covariance_action_le_speed (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z x : E) :
    ‖posteriorCovariance π₀ u z x‖ ≤ sqrt (covarianceEnergy π₀ u z)*‖x‖ := by
  let C := posteriorCovariance π₀ u z
  let e := EuclideanSpace.basisFun ι ℝ
  have main : ‖C x‖^2 ≤ covarianceEnergy π₀ u z*‖x‖^2 := by
    rw [←e.sum_sq_inner_right (C x),covarianceEnergy_eq_sum_norm_sq,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [←posteriorCovariance_symmetric π₀ u z (e i) x]
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (C (e i)) x) 2
  rw [←sqrt_sq (norm_nonneg (C x)),←sqrt_sq (norm_nonneg x),←sqrt_mul (covarianceEnergy_nonneg π₀ u z)]
  exact sqrt_le_sqrt main

theorem occupation_observable_bounds (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z x : E) :
    0≤occupationDirectionalObservable π₀ u z x ∧
      occupationDirectionalObservable π₀ u z x≤‖posteriorFluctuation π₀ u z x‖^2 := by
  let U := posteriorFluctuation π₀ u z x
  let C := posteriorCovariance π₀ u z
  let g := sqrt (covarianceEnergy π₀ u z)
  change 0≤⟪U,C U⟫_ℝ/g ∧ ⟪U,C U⟫_ℝ/g≤‖U‖^2
  have hp : 0≤⟪U,C U⟫_ℝ := by rw [real_inner_comm];exact posteriorCovariance_nonneg π₀ u z U
  refine ⟨div_nonneg hp (sqrt_nonneg _),?_⟩
  by_cases hg : g=0
  · simp [hg]
  apply (div_le_iff₀ (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hg))).mpr
  calc
    ⟪U,C U⟫_ℝ ≤ ‖U‖*‖C U‖ := real_inner_le_norm _ _
    _ ≤ ‖U‖*(g*‖U‖) := mul_le_mul_of_nonneg_left (covariance_action_le_speed π₀ u z U) (norm_nonneg U)
    _ = _ := by ring

theorem occupation_observable_mean (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) :
    (∫ x, occupationDirectionalObservable π₀ u z x ∂posterior π₀ u z)=sqrt (covarianceEnergy π₀ u z) := by
  classical
  let C := posteriorCovariance π₀ u z
  let e := EuclideanSpace.basisFun ι ℝ
  let U := posteriorFluctuation π₀ u z
  let ν := posterior π₀ u z
  let g := sqrt (covarianceEnergy π₀ u z)
  let K := fun x ↦ (innerSL ℝ (U x)).smulRight (U x)
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := ∑ i, (innerSL ℝ (C (e i))).comp (ContinuousLinearMap.apply ℝ E (e i))
  have applyL (B : E →L[ℝ] E) : L B=∑ i, ⟪C (e i),B (e i)⟫_ℝ := by simp [L]
  have evalK (x : E) : L (K x)=⟪U x,C (U x)⟫_ℝ := by
    rw [applyL]
    simp only [K,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,real_inner_smul_right]
    simp_rw [show ∀ i, ⟪C (e i),U x⟫_ℝ=⟪e i,C (U x)⟫_ℝ from fun i ↦ posteriorCovariance_symmetric π₀ u z _ _]
    rw [e.sum_inner_mul_inner]
  have mean : (∫ x, K x ∂ν)=C := (posteriorCovariance_eq_integral_rank π₀ u z).symm
  change (∫ x, ⟪U x,C (U x)⟫_ℝ/g ∂ν)=g
  simp_rw [←evalK]
  rw [integral_div,L.integral_comp_comm (integrable_posterior_rank_fluctuation π₀ u z),mean,applyL]
  simp only [real_inner_self_eq_norm_sq]
  rw [show (∑ i, ‖C (e i)‖^2)=covarianceEnergy π₀ u z from (covarianceEnergy_eq_sum_norm_sq π₀ u z).symm]
  have sq : g^2=covarianceEnergy π₀ u z := sq_sqrt (covarianceEnergy_nonneg π₀ u z)
  rw [←sq]
  by_cases hg : g=0 <;> simp [hg,pow_two]

/-- Moment splitting before multiplying by the stopped history weight. -/
theorem occupation_gamma_truncation (π₀ : Measure E) [IsProbabilityMeasure π₀] (u D : ℝ) (z : E) (hD : 0≤D) :
    let U := posteriorFluctuation π₀ u z
    let ν := posterior π₀ u z
    (∫ x, (occupationDirectionalObservable π₀ u z x)^2 ∂ν) ≤
      D*sqrt (covarianceEnergy π₀ u z)+(∫ x, if D<‖U x‖^2 then ‖U x‖^4 else 0 ∂ν) := by
  intro U ν
  let B := occupationDirectionalObservable π₀ u z
  let tail := fun x ↦ if D<‖U x‖^2 then ‖U x‖^4 else 0
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have it : Integrable tail ν := ((memLp_posteriorFluctuation π₀ u z 4).integrable_norm_pow').indicator (measurableSet_lt measurable_const (mU.norm.pow_const 2))
  have mb := occupation_observable_L2 π₀ u z
  rw [←occupation_observable_mean π₀ u z,←integral_const_mul,←integral_add ((mb.integrable (by norm_num)).const_mul D) it]
  apply integral_mono ((memLp_two_iff_integrable_sq mb.aestronglyMeasurable).mp mb)
    (((mb.integrable (by norm_num)).const_mul D).add it)
  intro x
  obtain ⟨p,b⟩ := occupation_observable_bounds π₀ u z x
  change B x^2≤D*B x+tail x
  dsimp only [tail]
  split
  · have h := pow_le_pow_left₀ p b 2
    change B x^2≤(‖U x‖^2)^2 at h
    exact (h.trans_eq (by ring)).trans (le_add_of_nonneg_left (mul_nonneg hD p))
  · rename_i h
    have stop : B x≤D := b.trans (le_of_not_gt h)
    nlinarith only [mul_nonneg (sub_nonneg.mpr stop) p]

end SqrtDiffusion.November
