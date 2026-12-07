import SqrtDiffusion.Algorithm.Execution.DispatchCountIntegrals

/-! # The genuine rejection probability, separate from the false-decision event -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal Classical
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "S" => CoarseSeed schedule.common.J (Fin data.d)
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

def dispatchLocalRejectEvent (a : C) (d : M) : Set S :=
  {gs | (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = false}

def dispatchLocalRejectProbability (a : C) (d : M) : ℝ≥0∞ :=
  (coarseSeedLaw schedule.common.J) (dispatchLocalRejectEvent schedule shift hx0 hx1 Cstar prior a d)

theorem measurableSet_dispatchLocalRejectEvent (a : C) (d : M) :
    MeasurableSet (dispatchLocalRejectEvent schedule shift hx0 hx1 Cstar prior a d) :=
  ((measurable_dispatchLocalSeedRun_fixed schedule shift hx0 hx1 Cstar (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) a d).fst.snd.snd.fst.eq_const false).setOf

theorem dispatchRejectIndicator_integral (a : C) (d : M) (b : ℝ≥0∞) :
    (∫⁻ gs : S, (if (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 = true
      then 0 else b) ∂coarseSeedLaw schedule.common.J) =
        dispatchLocalRejectProbability schedule shift hx0 hx1 Cstar prior a d * b := by
  let B := dispatchLocalRejectEvent schedule shift hx0 hx1 Cstar prior a d
  have hB : MeasurableSet B := measurableSet_dispatchLocalRejectEvent schedule shift hx0 hx1 Cstar prior a d
  calc
    _ = ∫⁻ gs, B.indicator (fun _ => b) gs ∂coarseSeedLaw schedule.common.J := by
      apply lintegral_congr_ae
      apply ae_of_all
      intro gs
      cases hh : (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs).1.2.2.1 <;>
        simp [B, Set.indicator, dispatchLocalRejectEvent, hh]
    _ = b * (coarseSeedLaw schedule.common.J) B := lintegral_indicator_const hB b
    _ = _ := mul_comm _ _

/-- Measurability of the literal seed-to-conditional-continuation law. -/
theorem measurable_dispatchConditionalLaw (a : C) (vs : List P) (next : Kernel M R)
    [IsMarkovKernel next] (d : M) :
    Measurable (fun gs : S =>
      let out := dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs
      if out.1.2.2.1 = true then Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)
      else (next ((d.reserve ((g).coarseInclusion a) A).reject a)).map
        (dispatchPrependRecord schedule shift hx0 hx1 a out)) := by
  have ho := measurable_dispatchLocalSeedRun_fixed schedule shift hx0 hx1 Cstar (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) a d
  have hi : Measurable (fun gs : S => (d, dispatchLocalSeedRun schedule shift hx0 hx1 Cstar (exactVarianceScore prior) a d gs)) :=
    measurable_const.prodMk ho
  have hm := (freshCoarseContinuation schedule shift hx0 hx1 a vs next).measurable.comp hi
  simpa only [Function.comp_def, freshCoarseContinuation_apply] using hm

end SqrtDiffusion.Algorithm
