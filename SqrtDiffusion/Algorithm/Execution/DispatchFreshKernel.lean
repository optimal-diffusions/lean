import SqrtDiffusion.Algorithm.Execution.DispatchRunMeasurable
import SqrtDiffusion.Algorithm.Execution.DispatchTapeLaw
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Independent fresh-draw semantics, stopping at the actual first handoff

This kernel is defined from local score code and fresh Gaussian binds, not as
an alias for the address-tape pushforward. Normalization is proved recursively.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "T" => List (ScoreEvent (Fin data.d))
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)
local notation "Seed" => CoarseSeed schedule.common.J (Fin data.d)
local notation "A" => schedule.common.localAllowance

def dispatchLocalSeedRun (a : C) (d : M) (seed : Seed) : CP × T :=
  run score (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a d.value
    seed.1.1 seed.1.2 (fun i j => seed.2 (i,j)))

include hscore in
theorem measurable_dispatchLocalSeedRun (a : C) :
    Measurable (fun q : M × Seed => dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a q.1 q.2) := by
  have hi : Measurable (fun q : M × Seed => (q.1.value, q.2)) :=
    ((measurable_dispatchMemory_value (schedule := schedule) (shift := shift)
      (hx0 := hx0) (hx1 := hx1)).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def, dispatchLocalSeedRun] using
    (measurable_exactCoarsePrecorrector schedule shift hx0 hx1 Cstar a score hscore).comp hi

/-- One independent full local Gaussian seed, with no future seed yet used. -/
def freshCoarseLocalKernel (a : C) : Kernel M (M × (CP × T)) :=
  ((Kernel.deterministic id measurable_id).prod (Kernel.const M (coarseSeedLaw schedule.common.J))).map
    (fun q : M × Seed => (q.1, dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a q.1 q.2))

include hscore in
theorem freshCoarseLocalKernel_markov (a : C) :
    IsMarkovKernel (freshCoarseLocalKernel schedule shift hx0 hx1 Cstar score a) := by
  apply Kernel.IsMarkovKernel.map
  exact measurable_fst.prodMk (measurable_dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score hscore a)

/-- Only the false prepared flag enters the recursively fresh continuation. -/
def freshCoarseContinuation (a : C) (vs : List P) (next : Kernel M R) : Kernel (M × (CP × T)) R := by
  classical
  exact Kernel.piecewise ((measurable_snd.fst.snd.snd.fst.eq_const true).setOf)
    (Kernel.deterministic (fun q => dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs q.1 q.2)
      (measurable_dispatchCoarseReadyRecord a vs measurable_fst measurable_snd))
    (((Kernel.deterministic id measurable_id).prod
      (next.comap (fun q : M × (CP × T) => (q.1.reserve ((g).coarseInclusion a) A).reject a)
        (((measurable_dispatchMemory_reject a).comp
          (measurable_dispatchMemory_reserve ((g).coarseInclusion a) A)).comp measurable_fst))).map
      (fun q => dispatchPrependRecord schedule shift hx0 hx1 a q.1.2 q.2))

theorem freshCoarseContinuation_markov (a : C) (vs : List P) (next : Kernel M R) [IsMarkovKernel next] :
    IsMarkovKernel (freshCoarseContinuation schedule shift hx0 hx1 a vs next) := by
  classical
  unfold freshCoarseContinuation
  have : IsMarkovKernel (((Kernel.deterministic id measurable_id).prod
      (next.comap (fun q : M × (CP × T) => (q.1.reserve ((g).coarseInclusion a) A).reject a)
        (((measurable_dispatchMemory_reject a).comp
          (measurable_dispatchMemory_reserve ((g).coarseInclusion a) A)).comp measurable_fst))).map
      (fun q => dispatchPrependRecord schedule shift hx0 hx1 a q.1.2 q.2)) :=
    Kernel.IsMarkovKernel.map _ (measurable_dispatchPrependRecord a measurable_fst.snd measurable_snd)
  infer_instance

def freshCoarseStepKernel (a : C) (vs : List P) (next : Kernel M R) : Kernel M R :=
  (freshCoarseContinuation schedule shift hx0 hx1 a vs next).comp
    (freshCoarseLocalKernel schedule shift hx0 hx1 Cstar score a)

include hscore in
theorem freshCoarseStepKernel_markov (a : C) (vs : List P) (next : Kernel M R) [IsMarkovKernel next] :
    IsMarkovKernel (freshCoarseStepKernel schedule shift hx0 hx1 Cstar score a vs next) := by
  let := freshCoarseContinuation_markov schedule shift hx0 hx1 a vs next
  let := freshCoarseLocalKernel_markov schedule shift hx0 hx1 Cstar score hscore a
  unfold freshCoarseStepKernel
  infer_instance

def freshFineKernel (a : F) (vs : List P) : Kernel M R :=
  Kernel.deterministic
    (fun d => dispatchFineRecord schedule shift hx0 hx1 a vs d
      (run score (exactFinePredictorProgram schedule shift hx0 hx1 a d.value)))
    (measurable_dispatchFineRecord a vs measurable_id (by
      simpa only [Function.comp_def] using
        (measurable_exactFinePredictor schedule shift hx0 hx1 a score hscore).comp
          (measurable_dispatchMemory_value (schedule := schedule) (shift := shift) (hx0 := hx0) (hx1 := hx1))))

instance freshFineKernel_markov (a : F) (vs : List P) :
    IsMarkovKernel (freshFineKernel schedule shift hx0 hx1 score hscore a vs) := by
  unfold freshFineKernel
  infer_instance

/-- Actual empty/budget/fine/coarse cases, with fresh randomness only at a reached coarse attempt. -/
def freshDispatchKernel (pending : List P) : Kernel M R := by
  classical
  exact match pending with
  | [] => Kernel.deterministic (fun d => ((.completed d, []), []))
      (((measurable_dispatchBoundary_completed measurable_id).prodMk measurable_const).prodMk measurable_const)
  | v :: vs =>
      Kernel.piecewise (show MeasurableSet {d : M | (N : ℝ) < d.reserved + A} from
        measurableSet_lt measurable_const (measurable_dispatchMemory_reserved.add_const A))
        (Kernel.deterministic (fun d => ((.exhausted v vs d, []), []))
          (((measurable_dispatchBoundary_exhausted measurable_const measurable_const measurable_id).prodMk
            measurable_const).prodMk measurable_const))
        (if hc : schedule.hF < ((g).intervalView v).length then
          let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
          freshCoarseStepKernel schedule shift hx0 hx1 Cstar score a vs
            (freshDispatchKernel ((g).coarseLeft a :: (g).coarseRight a :: vs))
        else freshFineKernel schedule shift hx0 hx1 score hscore ⟨v, le_of_not_gt hc⟩ vs)
termination_by (exactGrid schedule shift hx0 hx1).frontierWeight pending
decreasing_by
  have h := (exactGrid schedule shift hx0 hx1).frontierWeight_reject_lt
    ((exactGrid schedule shift hx0 hx1).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc) vs
  simpa only [testedCoarse_inclusion] using h

instance freshDispatchKernel_markov (pending : List P) :
    IsMarkovKernel (freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore pending) := by
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending with
  | h k ih =>
    classical
    cases pending with
    | nil => rw [freshDispatchKernel]; infer_instance
    | cons v vs =>
      rw [freshDispatchKernel]
      split_ifs with hc
      ·
        let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
        have hlt := (g).frontierWeight_reject_lt a vs
        have hincl : (g).coarseInclusion a = v := testedCoarse_inclusion _ _ _ _ _
        rw [hincl, he] at hlt
        let := ih _ hlt _ rfl
        let := freshCoarseStepKernel_markov schedule shift hx0 hx1 Cstar score hscore a vs
          (freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore
            ((g).coarseLeft a :: (g).coarseRight a :: vs))
        infer_instance
      · infer_instance

end SqrtDiffusion.Algorithm
