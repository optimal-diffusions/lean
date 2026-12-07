import SqrtDiffusion.November.PhysicalGammaTailBudget
import SqrtDiffusion.Channel.PosteriorThetaConditional

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Recover the cutoff directly from the support covering hypothesis, with
the same D=4096(d+q) used by the physical stopped covector estimate. -/
theorem rebuilt_intrinsic_gamma_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u δ d q : ℝ} (hδ : 0<δ) (hu : u≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 0≤q) :
    exp (2*q)*(∫ z,physicalGammaTail π₀ (4096*(d+q)) u z ∂outputLaw π₀ u)≤1 := by
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have lg : log (8/(1/32:ℝ)^2) ≤ 13 := by
    rw [show (8/(1/32:ℝ)^2)=(2:ℝ)^13 by norm_num,Real.log_pow]
    have small := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at *
    linarith
  apply physical_gammaTail_of_intrinsic_exp π₀ u (4096*(d+q)) q (1/32) (16*d) (by norm_num)
    (by linarith only [lg,d1,hq])
  · exact (joint_theta_exp_integrable_and_bound π₀ u).1
  · exact (joint_theta_exp_le_intrinsic π₀ hδ hu).trans (exp_le_exp.mpr (by linarith only [hd]))

end SqrtDiffusion.November
