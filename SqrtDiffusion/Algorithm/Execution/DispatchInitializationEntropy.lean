import SqrtDiffusion.Algorithm.Execution.DispatchInitializationLaw
import SqrtDiffusion.Algorithm.Execution.InitializationLaw

/-! # Source initialization entropy for the actual full adaptive dispatch record -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory InformationTheory Execution ScoreProgram
open SqrtDiffusion.Probability
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (μ : Measure (ExactControllerValue data)) [IsProbabilityMeasure μ]
variable (hμ : MemLp id 2 μ) (hm : ∫ z, ‖z‖^2 ∂μ ≤ (data.d : ℝ))
variable (hscore : Measurable (Function.uncurry score))
include hμ hm hscore

/-- Singular and noncentered initial laws are allowed; every failed attempt remains in the output. -/
theorem initialDispatchLaw_klDiv_le :
    klDiv (initialDispatchLaw schedule shift hx0 hx1 Cstar N score (Channel.outputLaw μ schedule.common.uMin))
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N score (stdGaussian (ExactControllerValue data))) ≤
      ENNReal.ofReal (data.xi^2 / (2 * c.CT * (schedule.common.W : ℝ))) := by
  have hb : schedule.common.initializationBudget = data.xi^2 / (2 * c.CT * (schedule.common.W : ℝ)) :=
    schedule.common.initializationBudget_eq
  rw [initialDispatchLaw_klDiv_eq schedule shift hx0 hx1 Cstar N score hscore, ← hb]
  exact @klDiv_initialization_le schedule.common μ ‹IsProbabilityMeasure μ› hμ hm

theorem initialDispatchLaw_distances :
    let _ := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
      (Channel.outputLaw μ schedule.common.uMin)
    let _ := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
      (stdGaussian (ExactControllerValue data))
    let P := initialDispatchLaw schedule shift hx0 hx1 Cstar N score (Channel.outputLaw μ schedule.common.uMin)
    let Q := initialDispatchLaw schedule shift hx0 hx1 Cstar N score (stdGaussian (ExactControllerValue data))
    klDiv P Q ≠ ∞ ∧ squaredHellinger P Q ≤ schedule.common.initializationBudget ∧
      totalVariationDistance P Q ≤ Real.sqrt schedule.common.initializationBudget := by
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
    (Channel.outputLaw μ schedule.common.uMin)
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
    (stdGaussian (ExactControllerValue data))
  apply initialization_distance_bounds _ _ _ schedule.common.initializationBudget_pos.le
  rw [schedule.common.initializationBudget_eq]
  exact initialDispatchLaw_klDiv_le schedule shift hx0 hx1 Cstar N score μ hμ hm hscore

theorem initialDispatchLaw_event (B : Set (DispatchFullRecord schedule shift hx0 hx1)) (hB : MeasurableSet B) :
    |(initialDispatchLaw schedule shift hx0 hx1 Cstar N score (Channel.outputLaw μ schedule.common.uMin)).real B -
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N score (stdGaussian (ExactControllerValue data))).real B| ≤
      Real.sqrt schedule.common.initializationBudget := by
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
    (Channel.outputLaw μ schedule.common.uMin)
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore
    (stdGaussian (ExactControllerValue data))
  apply initialization_event_transfer _ _ _ schedule.common.initializationBudget_pos.le _ B hB
  rw [schedule.common.initializationBudget_eq]
  exact initialDispatchLaw_klDiv_le schedule shift hx0 hx1 Cstar N score μ hμ hm hscore

omit hscore in
/-- The source score itself discharges the joint measurability hypothesis. -/
theorem initialDispatchLaw_exactScore_klDiv_le :
    klDiv (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore μ)
        (Channel.outputLaw μ schedule.common.uMin))
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N (exactVarianceScore μ)
        (stdGaussian (ExactControllerValue data))) ≤
      ENNReal.ofReal (data.xi^2 / (2 * c.CT * (schedule.common.W : ℝ))) :=
  initialDispatchLaw_klDiv_le schedule shift hx0 hx1 Cstar N (exactVarianceScore μ) μ hμ hm
    (measurable_exactVarianceScore μ)

end SqrtDiffusion.Algorithm
