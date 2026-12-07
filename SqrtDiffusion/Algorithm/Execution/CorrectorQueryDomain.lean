import SqrtDiffusion.Algorithm.Execution.CorrectorSourceGuide

/-! # Domain of every actual physical corrector request -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

theorem correctorDriftProgram_replies_query_time (heta : 0 < eta) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent ι)}
    (hr : Replies (correctorDriftProgram hJ s h eta R z m stored sigma x) value trace)
    (e : ScoreEvent ι) (he : e ∈ trace) : e.1.time ∈ Icc s (s + h) := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h)
  · rw [correctorDriftProgram, ite_eq_left hs] at hr
    obtain ⟨raw, _, rfl⟩ := (replies_correctorDriftCore_iff hJ s h eta R z m stored sigma x value trace).mp hr
    have heq := List.mem_singleton.mp he
    rw [heq]
    exact correctorQueryTime_mem s h eta heta hs
  · rw [correctorDriftProgram, ite_eq_right hs] at hr
    obtain ⟨_, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp at he

end SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.Algorithm
open Execution Set
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)

theorem exactFineCorrector_geometry (v : ExactFinePredictorAddress schedule shift hx0 hx1) :
    let cell := (exactGrid schedule shift hx0 hx1).intervalView v.val
    schedule.common.uMin ≤ cell.left ∧ 0 < cell.length ∧ cell.length ≤ schedule.hC ∧
      cell.left + cell.length ≤ schedule.common.uMax := by
  have hb := (exactGrid schedule shift hx0 hx1).intervalView_bounds schedule.hF_pos (by decide : 1 ≤ 3) v.val
  refine ⟨hb.1, ?_, v.property.trans schedule.hF_lt_hC.le, ?_⟩
  · dsimp [InitialCell.length]
    linarith [hb.2.1]
  · have he : ((exactGrid schedule shift hx0 hx1).intervalView v.val).left +
        ((exactGrid schedule shift hx0 hx1).intervalView v.val).length =
        ((exactGrid schedule shift hx0 hx1).intervalView v.val).right := by
      dsimp [InitialCell.length]; ring
    rw [he]
    exact hb.2.2

theorem exactCoarseCorrector_geometry (v : ExactCoarsePrefixAddress schedule shift hx0 hx1) :
    let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
    schedule.common.uMin ≤ cell.left ∧ 0 < cell.length ∧ cell.length ≤ schedule.hC ∧
      cell.left + cell.length ≤ schedule.common.uMax := by
  obtain ⟨hs, hh, _, hhi, hend⟩ := exactCoarsePrefixCell_geometry schedule shift hx0 hx1 v
  exact ⟨hs, hh, hhi, by linarith⟩

end SqrtDiffusion.Algorithm
