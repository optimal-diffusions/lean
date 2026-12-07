import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryProgram
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixCount

/-! # Literal coarse pre-corrector program: update, test, and immediately stop -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

abbrev CoarseRoundRecord (J : ℕ) (ι : Type u) :=
  CoarseArray J ι × (Bool × List (CoarseAuxRecord J ι))
abbrev CoarseLoopResult (J : ℕ) (ι : Type u) :=
  Bool × CoarseStored J ι × List (CoarseRoundRecord J ι)
abbrev CoarsePreparedResult (J : ℕ) (ι : Type u) :=
  CoarsePrefixResult J ι × List (Fin J → EuclideanSpace ℝ ι) × CoarseLoopResult J ι

def coarseRoundAllowance (J : ℕ) : ℕ := J ^ 2 + (2 * J ^ 2) * (J + 1)
def coarsePreparedAllowance (J : ℕ) : ℕ := 2 + 2 * J + J * coarseRoundAllowance J

theorem coarsePreparedAllowance_eq (J : ℕ) :
    coarsePreparedAllowance J = 2 * J ^ 4 + 3 * J ^ 3 + 2 * J + 2 := by
  unfold coarsePreparedAllowance coarseRoundAllowance
  ring

namespace CoarsePrefixResult
variable {J : ℕ}
def cache : CoarsePrefixResult J ι → E
  | .startRejected m _ | .lookaheadRejected m _ _ | .mixedRejected m _ _ _ | .ready m _ _ _ => m

/-- Exactly the arrays already used in the pr, including its rejecting test. -/
def usedSeeds (g0 g1 : Fin J → E) (r : CoarsePrefixResult J ι) : List (Fin J → E) :=
  if r.startPassed then [g0, g1] else [g0]
end CoarsePrefixResult

variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)

/-- The current round is fully queried before its tests; all tests precede any next round. -/
def coarseLoopProgram : (n : ℕ) → (Fin n → Posterior.HullIndex J → Fin J → E) →
    CoarseStored J ι → ScoreProgram ι (CoarseLoopResult J ι)
  | 0, _, previous => .done (true, previous, [])
  | n + 1, gs, previous =>
      (coarseRoundProgram hJ s h z m previous).bind fun values =>
        (coarseAuxBlockProgram hJ s h Cstar z m δ L values (gs 0)).bind fun block =>
          if block.1 then
            (coarseLoopProgram n (fun i => gs i.succ) (some values)).map fun tail =>
              (tail.1, tail.2.1, (values, block) :: tail.2.2)
          else .done (false, some values, [(values, block)])

theorem coarseLoopProgram_atMost (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    CallsAtMost (n * coarseRoundAllowance J)
      (coarseLoopProgram hJ s h Cstar z m δ L n gs previous) := by
  induction n generalizing previous with
  | zero => exact .done _ _
  | succ n ih =>
    have hnext (values : CoarseArray J ι) (block : Bool × List (CoarseAuxRecord J ι)) :
        CallsAtMost (n * coarseRoundAllowance J)
          (if block.1 then
            (coarseLoopProgram hJ s h Cstar z m δ L n (fun i => gs i.succ) (some values)).map
              (fun tail => (tail.1, tail.2.1, (values, block) :: tail.2.2))
           else .done (false, some values, [(values, block)])) := by
      split
      · exact (ih _ _).map _
      · exact .done _ _
    have ht := (coarseRoundProgram_exactCalls hJ s h z m previous).atMost.bind _ fun values =>
      (coarseAuxBlockProgram_atMost hJ s h Cstar z m δ L values (gs 0)).bind _ (hnext values)
    convert ht using 1 <;> first | rfl | simp [coarseRoundAllowance, Nat.succ_mul]; omega

/-- A complete local predictor/test record, still awaiting the actual corrector. -/
def coarsePrecorrectorProgram (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    ScoreProgram ι (CoarsePreparedResult J ι) :=
  (coarsePrefixProgram s h z δ L ell J g0 g1).bind fun pr =>
    if pr.isReady then
      (coarseLoopProgram hJ s h Cstar z pr.cache δ L J gs none).map
        (fun result => (pr, pr.usedSeeds g0 g1, result))
    else .done (pr, pr.usedSeeds g0 g1, (false, none, []))

omit m in
theorem coarsePrecorrectorProgram_atMost (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    CallsAtMost (coarsePreparedAllowance J)
      (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) := by
  apply (coarsePrefixProgram_atMost s h z δ L ell J g0 g1).bind
  intro pr
  split
  · exact (coarseLoopProgram_atMost hJ s h Cstar z pr.cache δ L J gs none).map _
  · exact .done _ _

end SqrtDiffusion.Algorithm.Execution
