import SqrtDiffusion.CurrentMatching.DDPM.Reversal
import SqrtDiffusion.CurrentMatching.DDPM.Scaling
import SqrtDiffusion.CurrentMatching.DDPM.Translation
import SqrtDiffusion.Diffusion.BrownianClockCausalSuffix

/-! The concave-clock noise transform is two exact Brownian reversals around
the established exponential clock transform, with genuine variance scaling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {c h : ℝ}

abbrev exponentialClockEnd (h : ℝ) := correctorClock 1 h

def concaveNoiseTransform (hc : 0<c) (hh : 0≤h)
    (w : VectorPath 0 (c*exponentialClockEnd h) ι) : VectorPath 0 h ι :=
  reversePath hh (dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh
    (reversePath (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh)
      (scalingPath hc (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh) w)))

theorem measurable_concaveNoiseTransform (hc : 0<c) (hh : 0≤h) :
    Measurable (concaveNoiseTransform (ι:=ι) hc hh) :=
  (measurable_reversePath hh).comp ((measurable_dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh).comp
    ((measurable_reversePath (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh)).comp
      (measurable_scalingPath hc (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh))))

theorem concaveNoiseTransform_law (hc : 0<c) (hh : 0≤h) :
    (vectorPathLaw (mul_nonneg hc.le (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh)) ι).map
      (concaveNoiseTransform hc hh)=vectorPathLaw hh ι := by
  have he : concaveNoiseTransform (ι:=ι) hc hh=
      reversePath hh ∘ dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh ∘
        reversePath (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh) ∘
          scalingPath hc (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh) := rfl
  rw [he,← Measure.map_map (measurable_reversePath hh)
    ((measurable_dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh).comp
      ((measurable_reversePath _).comp (measurable_scalingPath hc _))),
    ← Measure.map_map (measurable_dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh)
      ((measurable_reversePath _).comp (measurable_scalingPath hc _)),
    ← Measure.map_map (measurable_reversePath _) (measurable_scalingPath hc _),
    scalingPath_law,reversePath_law,dampedClockPathTransform_law,reversePath_law]

end SqrtDiffusion.CurrentMatching.DDPM
