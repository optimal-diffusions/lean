import SqrtDiffusion.CurrentMatching.DDPM.ConcaveClock
import SqrtDiffusion.CurrentMatching.DDPM.PhysicalClock
import SqrtDiffusion.CurrentMatching.DDPM.EndpointCast

/-! A standard Brownian path on the literal DDPM time interval is transformed
using the actual concave clock, with no approach to its singular endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {a b : ℝ}

def ddpmBrownianPath (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) : VectorPath a b ι :=
  translationPath hab (concaveNoiseTransform (ddpmScaling_pos b) (sub_nonneg.mpr hab)
    (endpointCast (ddpmClock_final_factor a b) w))

theorem measurable_ddpmBrownianPath (hab : a≤b) : Measurable (ddpmBrownianPath (ι:=ι) hab) :=
  (measurable_translationPath hab).comp
    ((measurable_concaveNoiseTransform (ddpmScaling_pos b) (sub_nonneg.mpr hab)).comp
      (measurable_endpointCast (ddpmClock_final_factor a b)))

theorem ddpmBrownianPath_law (hab : a≤b) :
    (vectorPathLaw (ddpmClock_nonneg hab) ι).map (ddpmBrownianPath hab)=vectorPathLaw hab ι := by
  have he : ddpmBrownianPath (ι:=ι) hab=
      translationPath hab ∘ concaveNoiseTransform (ddpmScaling_pos b) (sub_nonneg.mpr hab) ∘
        endpointCast (ddpmClock_final_factor a b) := rfl
  rw [he,← Measure.map_map (measurable_translationPath hab)
    ((measurable_concaveNoiseTransform (ddpmScaling_pos b) (sub_nonneg.mpr hab)).comp (measurable_endpointCast _)),
    ← Measure.map_map (measurable_concaveNoiseTransform (ddpmScaling_pos b) (sub_nonneg.mpr hab))
      (measurable_endpointCast _),
    endpointCast_law (ddpmClock_final_factor a b) (ddpmClock_nonneg hab)
      (mul_nonneg (ddpmScaling_pos b).le (correctorClock_nonneg (by norm_num : (0:ℝ)<1) (sub_nonneg.mpr hab))),
    concaveNoiseTransform_law,translationPath_law]

theorem ddpmBrownianPath_initial (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) :
    ddpmBrownianPath hab w ⟨a,le_rfl,hab⟩=0 := by
  simp [ddpmBrownianPath,translationPath,concaveNoiseTransform,reversePath,translationNode,reversalNode]

def ddpmObservationNode (_hab : a≤b) (u : Icc a b) : Icc (0:ℝ) (ddpmClock a b):=
  ⟨ddpmClock a u,ddpmClock_nonneg u.property.1,(ddpmClock_strictMono a).monotone u.property.2⟩

def physicalSignal (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) (u : ℝ) : EuclideanSpace ℝ ι:=
  forcingExtension (ddpmClock_nonneg hab) w (ddpmClock a u)

theorem physicalSignal_of_mem (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) (u : Icc a b) :
    physicalSignal hab w u=w (ddpmObservationNode hab u) :=
  forcingExtension_of_mem (ddpmClock_nonneg hab) w (ddpmObservationNode hab u).property

theorem continuous_physicalSignal (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) :
    Continuous (physicalSignal hab w) := by
  exact (forcingExtension (ddpmClock_nonneg hab) w).continuous.comp
    (continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_ddpmClock a u).continuousAt))

theorem physicalSignal_initial (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) :
    physicalSignal hab w a=w ⟨0,le_rfl,ddpmClock_nonneg hab⟩ := by
  unfold physicalSignal
  rw [ddpmClock_initial,forcingExtension_of_mem (ddpmClock_nonneg hab) w ⟨le_rfl,ddpmClock_nonneg hab⟩]

end SqrtDiffusion.CurrentMatching.DDPM
