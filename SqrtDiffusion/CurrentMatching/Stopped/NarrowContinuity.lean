import SqrtDiffusion.Channel.Averaging
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Narrow continuity is derived on the one fixed prior × Gaussian space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem continuous_integral_outputLaw (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (f : BoundedContinuousFunction E ℝ) :
    Continuous (fun u => ∫ z,f z ∂outputLaw prior u) := by
  have he : (fun u => ∫ z,f z ∂outputLaw prior u)=
      fun u => ∫ p : E × E,f (Real.exp u • p.1+p.2) ∂prior.prod (stdGaussian E) := by
    funext u
    rw [outputLaw,scaledOutput,integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  rw [he]
  apply continuous_of_dominated
    (F:=fun (u : ℝ) (p : E × E) => f (Real.exp u • p.1+p.2))
    (μ:=prior.prod (stdGaussian E)) (bound:=fun _ => ‖f‖)
    (fun u => (by fun_prop : Continuous (fun p : E × E => f (Real.exp u • p.1+p.2))).aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun p => f.norm_coe_le_norm _)) (integrable_const _)
  exact Eventually.of_forall (fun p => by fun_prop)

end SqrtDiffusion.CurrentMatching.Stopped
