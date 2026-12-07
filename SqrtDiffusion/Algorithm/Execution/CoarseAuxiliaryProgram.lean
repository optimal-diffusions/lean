import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliary
import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence

/-! # Actually reached auxiliary moment records and immediate rejection -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Index, actual nominal point, actually used Gaussian array and full returned test data. -/
abbrev CoarseAuxRecord (J : ℕ) (ι : Type u) :=
  Posterior.HullIndex J × EuclideanSpace ℝ ι × (Fin J → EuclideanSpace ℝ ι) ×
    Tests.ExactMomentRun (ι := ι) J

variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι)
variable (δ L : ℝ) (values : CoarseArray J ι)

def coarseAuxTestProgram (k : Posterior.HullIndex J) (gs : Fin J → E) :
    ScoreProgram ι (CoarseAuxRecord J ι) :=
  let x := coarseAuxPoint hJ s h Cstar z m values k
  (momentProgram (s + 3 * h) (Real.exp (3 * h)) x m δ J gs).map
    (fun result => (k, x, gs, result))

def coarseAuxAccept (r : CoarseAuxRecord J ι) : Bool := decide (r.2.2.2.momentStatistic ≤ L)

/-- Seeds are selected only at the reached ordinal; all later blocks remain unobserved. -/
def coarseAuxBlockProgram (gs : Posterior.HullIndex J → Fin J → E) :
    ScoreProgram ι (Bool × List (CoarseAuxRecord J ι)) :=
  untilReject (coarseAuxAccept L) (2 * J ^ 2) fun l =>
    let k := (coarseAuxOrdinal J).symm l
    coarseAuxTestProgram hJ s h Cstar z m δ values k (gs k)

theorem coarseAuxTestProgram_exactCalls (k : Posterior.HullIndex J) (gs : Fin J → E) :
    ExactCalls (J + 1) (coarseAuxTestProgram hJ s h Cstar z m δ values k gs) :=
  (momentProgram_exactCalls _ _ _ _ _ _ _).map _

theorem coarseAuxBlockProgram_atMost (gs : Posterior.HullIndex J → Fin J → E) :
    CallsAtMost ((2 * J ^ 2) * (J + 1))
      (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs) :=
  untilReject_atMost _ _ _ _ (fun _ => (coarseAuxTestProgram_exactCalls _ _ _ _ _ _ _ _ _ _).atMost)

theorem coarseAuxBlockProgram_replies_count (gs : Posterior.HullIndex J → Fin J → E)
    {r : Bool × List (CoarseAuxRecord J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs) r trace) :
    trace.length = r.2.length * (J + 1) ∧ r.2.length ≤ 2 * J ^ 2 ∧
      (r.1 = true → r.2.length = 2 * J ^ 2) :=
  untilReject_replies_count _ _ _ _
    (fun _ => coarseAuxTestProgram_exactCalls _ _ _ _ _ _ _ _ _ _) hr

end SqrtDiffusion.Algorithm.Execution
