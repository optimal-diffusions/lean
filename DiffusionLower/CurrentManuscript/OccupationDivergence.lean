import DiffusionLower.CurrentManuscript.OccupationCenteredMoments

/-! Coordinate differentiation of the covariance times the residual. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 600000

theorem occupation_coordinate_divergence_of_derivative {F : E → E} {z : E}
    {D : E →L[ℝ] E} (hF : HasFDerivAt F D z) :
    (∑i,lineDeriv ℝ (fun y => ⟪EuclideanSpace.basisFun ι ℝ i,F y⟫_ℝ) z
      (EuclideanSpace.basisFun ι ℝ i))=operatorTrace D := by
  classical
  have row i := ((innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).hasFDerivAt.comp z hF).hasLineDerivAt
    (EuclideanSpace.basisFun ι ℝ i)
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply] at row
  calc
    _ = ∑i,⟪EuclideanSpace.basisFun ι ℝ i,D (EuclideanSpace.basisFun ι ℝ i)⟫_ℝ :=
      Finset.sum_congr rfl (fun i _ => (row i).lineDeriv)
    _ = _ := (LinearMap.trace_eq_sum_inner D.toLinearMap (EuclideanSpace.basisFun ι ℝ)).symm

theorem occupation_trace_third_contraction (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z r : E) :
    operatorTrace ((∫x,(innerSL ℝ (posteriorFluctuation μ u z x)).smulRight
      (rankBilinear (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x))
        ∂posterior μ u z).flip r)=⟪r,occupationThirdMoment μ u z⟫_ℝ := by
  let U := posteriorFluctuation μ u z
  let ν := posterior μ u z
  have hi := integrable_posterior_third_rank μ u z
  have hEq : (∫x,(innerSL ℝ (U x)).smulRight (rankBilinear (U x) (U x)) ∂ν).flip r=
      ∫x,⟪U x,r⟫_ℝ • rankBilinear (U x) (U x) ∂ν := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.flip_apply,ContinuousLinearMap.integral_apply hi]
    change (∫x,⟪U x,v⟫_ℝ • rankBilinear (U x) (U x) ∂ν) r=_
    rw [ContinuousLinearMap.integral_apply (integrable_fluctuation_inner_smul_rank μ u z v),
      ContinuousLinearMap.integral_apply (integrable_fluctuation_inner_smul_rank μ u z r)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_apply,rankBilinear_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul]
    rw [mul_comm]
  change operatorTrace ((∫x,(innerSL ℝ (U x)).smulRight (rankBilinear (U x) (U x)) ∂ν).flip r)=_
  rw [hEq,←operatorTrace.integral_comp_comm (integrable_fluctuation_inner_smul_rank μ u z r),
    occupationThirdMoment,←integral_inner (integrable_occupation_third_moment μ u z)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_smul,rankBilinear_apply,operatorTrace_smulRight,innerSL_apply_apply,
    real_inner_self_eq_norm_sq,inner_smul_right,smul_eq_mul]
  rw [real_inner_comm (U x) r]
  ring

theorem occupation_covariance_residual_divergence (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    (∑i,lineDeriv ℝ (fun y => ⟪EuclideanSpace.basisFun ι ℝ i,
      posteriorCovariance μ u y (y-posteriorMean μ u y)⟫_ℝ) z (EuclideanSpace.basisFun ι ℝ i))=
      ⟪z-posteriorMean μ u z,occupationThirdMoment μ u z⟫_ℝ+
        operatorTrace (posteriorCovariance μ u z)-covarianceEnergy μ u z := by
  let C := posteriorCovariance μ u z
  let r := z-posteriorMean μ u z
  have dc := hasFDerivAt_posteriorCovariance_centered μ hμ u z
  have dr := (hasFDerivAt_id z).sub (hasFDerivAt_posteriorMean μ hμ u z)
  have hh := occupation_coordinate_divergence_of_derivative (dc.clm_apply dr)
  simp only [Pi.sub_apply,id_eq] at hh
  rw [hh]
  have hLin : C.comp (ContinuousLinearMap.id ℝ E-C)=C-C.comp C := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,sub_apply,
      ContinuousLinearMap.id_apply,map_sub]
  change operatorTrace (C.comp (ContinuousLinearMap.id ℝ E-C)+_)=_
  rw [hLin,map_add,map_sub,occupation_trace_third_contraction]
  change operatorTrace C-covarianceEnergy μ u z+⟪r,occupationThirdMoment μ u z⟫_ℝ=_
  ring

end DiffusionLower.CurrentManuscript
