import SqrtDiffusion.November.FrozenOccupationGamma
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Real SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem window_inner_pair_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : Ω → E} (mX : Measurable X) (mY : Measurable Y) (iX : MemLp X 2 ν) (iY : MemLp Y 2 ν) :
    Integrable (fun z : Ω×Ω ↦ ⟪X z.1,Y z.2⟫_ℝ^2) (ν.prod ν) := by
  apply (iX.norm.integrable_sq.mul_prod iY.norm.integrable_sq).mono' (by fun_prop)
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow,←sq_abs ⟪_,_⟫_ℝ]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm _ _)

/-- A common displacement of both posterior copies can only increase the
mean square of their inner product. Center in each independent copy in turn. -/
theorem window_pair_centering {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω → E) (m : E) (mU : Measurable U) (hU : MemLp U 2 ν) (mean : ∫ x,U x ∂ν=0) :
    (∫ z : Ω×Ω, ⟪U z.1,U z.2⟫_ℝ^2 ∂ν.prod ν) ≤
      ∫ z : Ω×Ω, ⟪U z.1+m,U z.2+m⟫_ℝ^2 ∂ν.prod ν := by
  let Y := fun x ↦ U x+m
  have my : Measurable Y := mU.add measurable_const
  have iy : MemLp Y 2 ν := hU.add (memLp_const m)
  have single (v : E) : (∫ x,⟪v,U x⟫_ℝ^2 ∂ν)≤∫ x,⟪v,Y x⟫_ℝ^2 ∂ν := by
    have i := hU.const_inner (𝕜 := ℝ) v
    have zero : (∫ x,⟪v,U x⟫_ℝ ∂ν)=0 := by rw [integral_inner (hU.integrable one_le_two),mean,inner_zero_right]
    have var := variance_le_expectation_sq (μ := ν) (X := fun x ↦ ⟪v,U x⟫_ℝ+⟪v,m⟫_ℝ) (by fun_prop)
    rw [variance_add_const i.aestronglyMeasurable,variance_eq_integral i.aemeasurable,zero] at var
    simpa only [Y,inner_add_right,sub_zero,Pi.pow_apply] using var
  have i0 := window_inner_pair_integrable mU mU hU hU
  have i1 := window_inner_pair_integrable mU my hU iy
  have i2 := window_inner_pair_integrable my my iy iy
  calc
    _ ≤ ∫ z : Ω×Ω,⟪U z.1,Y z.2⟫_ℝ^2 ∂ν.prod ν := by
      rw [integral_prod _ i0,integral_prod _ i1]
      exact integral_mono i0.integral_prod_left i1.integral_prod_left (fun x ↦ single (U x))
    _ ≤ _ := by
      rw [integral_prod_symm _ i1,integral_prod_symm _ i2]
      apply integral_mono i1.integral_prod_right i2.integral_prod_right
      intro y
      simpa only [real_inner_comm (Y y)] using single (Y y)

/-- The squared physical Frobenius norm is exactly the nominal pair Gram moment. -/
theorem window_posterior_pair_gram (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u : ℝ) (z : E) :
    let ν := posterior π₀ u z
    let U := posteriorFluctuation π₀ u z
    (∫ p : E×E, ⟪U p.1,U p.2⟫_ℝ^2 ∂ν.prod ν) = covarianceEnergy π₀ u z := by
  intro ν U
  let C := posteriorCovariance π₀ u z
  let e := EuclideanSpace.basisFun ι ℝ
  let R := fun x ↦ (innerSL ℝ (U x)).smulRight (U x)
  let A : (E →L[ℝ] E) →L[ℝ] ℝ := ∑ i, (innerSL ℝ (C (e i))).comp (ContinuousLinearMap.apply ℝ E (e i))
  have Aeval (B : E →L[ℝ] E) : A B=∑ i, ⟪C (e i),B (e i)⟫_ℝ := by simp [A]
  have rank (x : E) : A (R x)=⟪U x,C (U x)⟫_ℝ := by
    rw [Aeval]
    simp only [R,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,real_inner_smul_right]
    simp_rw [show ∀ i, ⟪C (e i),U x⟫_ℝ=⟪e i,C (U x)⟫_ℝ from fun i ↦ posteriorCovariance_symmetric π₀ u z _ _]
    rw [e.sum_inner_mul_inner]
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have lp := memLp_posteriorFluctuation π₀ u z 2
  have row x : (∫ y,⟪U x,U y⟫_ℝ^2 ∂ν) = A (R x) := by
    rw [rank,←real_inner_comm (U x) (C (U x)),posteriorCovariance_inner_eq_integral π₀ u z hπ]
    simp [ν,U,posteriorFluctuation,pow_two]
  rw [integral_prod _ (window_inner_pair_integrable mU mU lp lp)]
  change (∫ x, (∫ y,⟪U x,U y⟫_ℝ^2 ∂ν) ∂ν) = _
  simp_rw [row]
  rw [A.integral_comp_comm (integrable_posterior_rank_fluctuation π₀ u z)]
  rw [show (∫ x,R x ∂ν)=C from (posteriorCovariance_eq_integral_rank π₀ u z).symm,Aeval]
  simpa only [real_inner_self_eq_norm_sq] using (covarianceEnergy_eq_sum_norm_sq π₀ u z).symm

/-- Covariance domination for the actual smoothed posterior at any fixed observation. -/
theorem window_posterior_covariance_le_raw (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u : ℝ) (z m : E) :
    let ν := posterior π₀ u z
    let Y := fun x ↦ exp u • x-m
    covarianceEnergy π₀ u z ≤ ∫ p : E×E, ⟪Y p.1,Y p.2⟫_ℝ^2 ∂ν.prod ν := by
  intro ν Y
  rw [←window_posterior_pair_gram π₀ hπ u z]
  have h := window_pair_centering ν (posteriorFluctuation π₀ u z) (posteriorMean π₀ u z-m)
    (by unfold posteriorFluctuation;fun_prop) (memLp_posteriorFluctuation π₀ u z 2) (integral_posteriorFluctuation π₀ u z)
  simpa only [Y,posteriorFluctuation,sub_add_sub_cancel] using h

end SqrtDiffusion.November
