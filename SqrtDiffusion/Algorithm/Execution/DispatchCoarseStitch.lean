import SqrtDiffusion.Algorithm.Execution.DispatchFreshSemantics
import SqrtDiffusion.Algorithm.Execution.DispatchUnusedSeed

/-! # A coarse attempt stitches its full payload and raw trace to the real continuation -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "Seed" => CoarseSeed schedule.common.J (Fin data.d)
local notation "A" => schedule.common.localAllowance

def dispatchCoarseStitch (a : C) (vs : List P) (d : M) (q : Seed × R) : R :=
  let out := dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d q.1
  if out.1.2.2.1 then dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out
  else dispatchPrependRecord schedule shift hx0 hx1 a out q.2

theorem measurable_dispatchCoarseStitch (hscore : Measurable (Function.uncurry score))
    (a : C) (vs : List P) (d : M) :
    Measurable (dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d) := by
  have ho := (measurable_dispatchLocalSeedRun_fixed schedule shift hx0 hx1 Cstar score hscore a d).comp
    (measurable_fst : Measurable (Prod.fst : Seed × R → Seed))
  have hg : MeasurableSet {q : Seed × R |
      (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d q.1).1.2.2.1 = true} :=
    (ho.fst.snd.snd.fst.eq_const true).setOf
  exact (measurable_dispatchCoarseReadyRecord a vs measurable_const ho).ite hg
    (measurable_dispatchPrependRecord a ho measurable_snd)

theorem dispatchCoarseStitch_prod (hscore : Measurable (Function.uncurry score))
    (a : C) (vs : List P) (d : M) (ν : Measure R) [IsProbabilityMeasure ν] :
    ((coarseSeedLaw schedule.common.J).prod ν).map
        (dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d) =
      (coarseSeedLaw schedule.common.J).bind (fun seed =>
        let out := dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d seed
        if out.1.2.2.1 = true then Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)
        else ν.map (dispatchPrependRecord schedule shift hx0 hx1 a out)) := by
  rw [dispatch_prod_map _ _ _ (measurable_dispatchCoarseStitch schedule shift hx0 hx1 Cstar score hscore a vs d)]
  congr 1
  funext seed
  by_cases h : (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d seed).1.2.2.1 = true
  · simp only [dispatchCoarseStitch, h, ite_true, Measure.map_const, measure_univ, one_smul]
  · simp [dispatchCoarseStitch, h]

theorem freshCoarseStepKernel_eq_prod (hscore : Measurable (Function.uncurry score))
    (a : C) (vs : List P) (next : Kernel M R) [IsMarkovKernel next] (d : M) :
    freshCoarseStepKernel schedule shift hx0 hx1 Cstar score a vs next d =
      ((coarseSeedLaw schedule.common.J).prod (next ((d.reserve ((g).coarseInclusion a) A).reject a))).map
        (dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d) := by
  rw [dispatchCoarseStitch_prod schedule shift hx0 hx1 Cstar score hscore,
    freshCoarseStepKernel_apply schedule shift hx0 hx1 Cstar score hscore]

/-- This is the unchanged program, including the whole rejected raw prefix. -/
theorem dispatchRun_coarse_stitch (N : ℕ) (seeds : S) (v : P) (vs : List P) (d : M)
    (hb : d.reserved + A ≤ N) (hc : schedule.hF < ((g).intervalView v).length) :
    let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
    run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds (v :: vs) d) =
      dispatchCoarseStitch schedule shift hx0 hx1 Cstar score a vs d
        (seeds a, run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds
          ((g).coarseLeft a :: (g).coarseRight a :: vs) ((d.reserve v A).reject a))) := by
  rw [dispatchProgram]
  simp only [not_lt_of_ge hb, ite_false, hc, dite_true, run_bind]
  dsimp only [dispatchCoarseStitch, dispatchLocalSeedRun]
  split_ifs <;> simp_all [run, run_map, dispatchCoarseReadyRecord, dispatchPrependRecord,
    testedCoarse_inclusion]

end SqrtDiffusion.Algorithm
