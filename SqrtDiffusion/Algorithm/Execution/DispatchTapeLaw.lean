import SqrtDiffusion.Algorithm.Execution.DispatchRecordMeasurable
import SqrtDiffusion.Algorithm.Execution.FiniteSeedDisintegration

/-! # The literal finite address product of the unchanged complete local Gaussian seed law -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)

def dispatchTapeLaw : Measure (DispatchSeedTape schedule shift hx0 hx1) :=
  Measure.pi fun _ : ExactCoarsePrefixAddress schedule shift hx0 hx1 =>
    coarseSeedLaw schedule.common.J

instance dispatchTapeLaw_probability : IsProbabilityMeasure (dispatchTapeLaw schedule shift hx0 hx1) := by
  unfold dispatchTapeLaw
  infer_instance

theorem dispatchTape_coordinate (a : ExactCoarsePrefixAddress schedule shift hx0 hx1) :
    MeasurePreserving (fun t : DispatchSeedTape schedule shift hx0 hx1 => t a)
      (dispatchTapeLaw schedule shift hx0 hx1) (coarseSeedLaw schedule.common.J) :=
  measurePreserving_eval _ a

theorem dispatchTape_independent :
    iIndepFun (fun a (t : DispatchSeedTape schedule shift hx0 hx1) => t a)
      (dispatchTapeLaw schedule shift hx0 hx1) :=
  iIndepFun_pi (fun _ => aemeasurable_id)

/-- A single full seed is independent of any full record insensitive to that coordinate. -/
theorem dispatchTape_fresh_joint {Y : Type*} [MeasurableSpace Y]
    (a : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (f : DispatchSeedTape schedule shift hx0 hx1 → Y) (hf : Measurable f)
    (hignore : ∀ s t : DispatchSeedTape schedule shift hx0 hx1,
      (∀ i, i ≠ a → s i = t i) → f s = f t) :
    (dispatchTapeLaw schedule shift hx0 hx1).map (fun t => (t a, f t)) =
      (coarseSeedLaw schedule.common.J).prod ((dispatchTapeLaw schedule shift hx0 hx1).map f) :=
  finiteSeed_coordinate_joint (coarseSeedLaw schedule.common.J) a
    ((fun _ => 0, fun _ => 0), fun _ _ => 0) f hf hignore

end SqrtDiffusion.Algorithm
