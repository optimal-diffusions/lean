import SqrtDiffusion.Algorithm.Execution.FiniteListOperations
import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence

/-! # Measurability of concrete finite early-stop composition

Component interpreter measurability is an explicit premise of this reusable
lemma; the actual auxiliary application proves it from the literal moment
formulas. No arbitrary continuation is claimed measurable.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory
universe u v w
variable {ι : Type u} [Fintype ι]
variable {X : Type v} [MeasurableSpace X]
variable {α : Type w} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem measurable_run_untilReject (score : ℝ → E → E) (accept : X → Bool)
    (ha : Measurable accept) (n : ℕ) (p : Fin n → α → ScoreProgram ι X)
    (hp : ∀ i, Measurable (fun a => run score (p i a))) :
    Measurable (fun a => run score (untilReject accept n (fun i => p i a))) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => hp i.succ)
    have hg : MeasurableSet {a | accept (run score (p 0 a)).1 = true} :=
      (measurableSet_singleton true).preimage (ha.comp (hp 0).fst)
    have hrecords := measurable_finiteList_cons (hp 0).fst ht.fst.snd
    have htrace := measurable_finiteList_append (hp 0).snd ht.snd
    have hy := (ht.fst.fst.prodMk hrecords).prodMk htrace
    have hn : Measurable (fun a => ((false, [(run score (p 0 a)).1]), (run score (p 0 a)).2)) :=
      ((measurable_const (a := false)).prodMk
        (measurable_finiteList_cons (hp 0).fst (measurable_const (a := ([] : List X))))).prodMk (hp 0).snd
    simpa only [run_untilReject_succ] using hy.ite hg hn

end SqrtDiffusion.Algorithm.Execution
