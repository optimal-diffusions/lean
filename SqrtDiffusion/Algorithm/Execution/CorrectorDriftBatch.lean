import SqrtDiffusion.Algorithm.Execution.CorrectorExactDrift

/-! # Actual finite request batches

This sequences supplied requests, including duplicates. It does not select
requests or assert the future bounded-drift simulator's request count.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Set MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

def correctorDriftBatch (N : ℕ) (requests : Fin N → ℝ × E) : ScoreProgram ι (Fin N → E) :=
  sequence N fun i => correctorDriftProgram hJ s h eta R z m stored (requests i).1 (requests i).2

theorem correctorDriftBatch_exactCalls (N : ℕ) (requests : Fin N → ℝ × E)
    (hreq : ∀ i, (requests i).1 ∈ Icc 0 (correctorClock eta h)) :
    ExactCalls N (correctorDriftBatch hJ s h eta R z m stored N requests) := by
  simpa only [Nat.mul_one, correctorDriftBatch] using exactCalls_sequence N 1
    (fun i => correctorDriftProgram hJ s h eta R z m stored (requests i).1 (requests i).2)
    (fun i => by simpa only [ite_eq_left (hreq i)] using
      correctorDriftProgram_exactCalls hJ s h eta R z m stored (requests i).1 (requests i).2)

omit [Fintype ι] in
private theorem flatten_ofFn_singletons {X : Type*} (N : ℕ) (f : Fin N → X) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append, ih]

theorem run_correctorDriftBatch (score : ℝ → E → E) (N : ℕ) (requests : Fin N → ℝ × E)
    (hreq : ∀ i, (requests i).1 ∈ Icc 0 (correctorClock eta h)) :
    run score (correctorDriftBatch hJ s h eta R z m stored N requests) =
      ((fun i => let q := correctorDriftQuery hJ s h eta z m stored (requests i).1 (requests i).2
        correctorDriftReply hJ s h eta R z m stored (requests i).1 (q.evaluate score)),
      List.ofFn (fun i => let q := correctorDriftQuery hJ s h eta z m stored (requests i).1 (requests i).2
        (q, score q.variance q.physicalPoint))) := by
  simp only [correctorDriftBatch, run_sequence, run_correctorDriftProgram, ite_eq_left (hreq _),
    flatten_ofFn_singletons]

theorem correctorDriftBatch_replies_count (N : ℕ) (requests : Fin N → ℝ × E)
    (hreq : ∀ i, (requests i).1 ∈ Icc 0 (correctorClock eta h))
    {values : Fin N → E} {trace : List (ScoreEvent ι)}
    (hr : Replies (correctorDriftBatch hJ s h eta R z m stored N requests) values trace) : trace.length = N :=
  (correctorDriftBatch_exactCalls hJ s h eta R z m stored N requests hreq).replies_length hr

theorem correctorDriftBatch_exact_values (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior]
    (N : ℕ) (requests : Fin N → ℝ × E) (hreq : ∀ i, (requests i).1 ∈ Icc 0 (correctorClock eta h)) (i : Fin N) :
    (run (exactVarianceScore prior) (correctorDriftBatch hJ s h eta R z m stored N requests)).1 i =
      correctorClip (Real.exp (-eta * correctorInverseClock eta (requests i).1) * R)
        (correctorUnclippedDrift hJ s h eta z m stored prior (requests i).1 (requests i).2) := by
  simp only [correctorDriftBatch, run_sequence]
  exact run_correctorDriftProgram_exact hJ s h eta R z m stored prior (hreq i) (requests i).2

end SqrtDiffusion.Algorithm.Execution
