import DiffusionLower.CurrentManuscript.OccupationMomentBounds
import SqrtDiffusion.November.OccupationPotentialSmooth

/-! Joint measurability of the actual tilted moment used in time averaging. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_joint_occupation_tilted_theta (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    Measurable (fun p : ℝ × E => rebuiltTiltTheta μ s p.1 p.2) := by
  let g : ℝ × E → ℝ × E := fun p => (p.1+log s,s • p.2)
  have mg : Measurable g := by fun_prop
  let κ := (posteriorKernel μ).comap g mg
  have h := (measurable_posteriorTheta μ).stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)
  convert h.measurable using 1
  funext p
  rfl

theorem measurable_joint_occupation_moment_mark (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (s : ℝ) :
    Measurable (fun p : ℝ × E => occupationMomentMark μ s p.1 p.2) := by
  have hV := (occupation_contDiff_potential μ hμ (1/64) s).continuous.measurable
  have hAbs : Measurable (fun p : ℝ × E => |occupationPotential μ (1/64) s p.1 p.2|) := by
    simpa only [Real.norm_eq_abs] using hV.norm
  exact ((measurable_trace_posteriorCovariance μ).add hAbs).add
    (measurable_joint_occupation_tilted_theta μ s)

end DiffusionLower.CurrentManuscript
