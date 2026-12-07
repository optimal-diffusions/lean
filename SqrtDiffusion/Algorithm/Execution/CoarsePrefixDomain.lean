import SqrtDiffusion.Algorithm.Execution.CoarsePrefixSchedule

/-! # Literal query times and actual original-grid coarse addresses -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem baselineEvents_time (score : ℝ → E → E) (s : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g0 : Fin N → E) (e : ScoreEvent ι) (he : e ∈ baselineEvents score s z δ N g0) :
    e.1.time = s := by
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl

theorem lookaheadEvents_time (score : ℝ → E → E) (s h : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g1 : Fin N → E) (e : ScoreEvent ι) (he : e ∈ lookaheadEvents score s h z δ N g1) :
    e.1.time = s + 3 * h := by
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl

theorem coarsePrefix_query_time (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) (e : ScoreEvent ι)
    (he : e ∈ (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).2) :
    e.1.time = s ∨ e.1.time = s + 3 * h := by
  rw [run_coarsePrefixProgram] at he
  split at he
  · rcases List.mem_append.mp he with h0 | h1
    · exact Or.inl (baselineEvents_time score s z δ N g0 e h0)
    · exact Or.inr (lookaheadEvents_time score s h z δ N g1 e h1)
  · exact Or.inl (baselineEvents_time score s z δ N g0 e he)

end SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.Algorithm
open ShiftedGrid Execution ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC)

abbrev ExactCoarsePrefixAddress := (exactGrid schedule x hx0 hx1).CoarseAddress schedule.hF 3

def exactCoarsePrefixCell (a : ExactCoarsePrefixAddress schedule x hx0 hx1) : InitialCell :=
  (exactGrid schedule x hx0 hx1).intervalView ((exactGrid schedule x hx0 hx1).coarseInclusion a)

theorem exactCoarsePrefixCell_geometry (a : ExactCoarsePrefixAddress schedule x hx0 hx1) :
    let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
    schedule.common.uMin ≤ cell.left ∧ 0 < cell.length ∧ schedule.hF < cell.length ∧
      cell.length ≤ schedule.hC ∧ cell.left + 3 * cell.length ≤ schedule.common.uMax := by
  let g := exactGrid schedule x hx0 hx1
  have hb := g.intervalView_bounds schedule.hF_pos (by decide : 1 ≤ 3) (g.coarseInclusion a)
  have hf := (g.coarseAddressEquiv schedule.hF_pos (by decide : 1 ≤ 3) a).property
  have hm := g.mesh_le_coarse a.2.1.val
  have hl := exactPotential_root_lookahead schedule x hx0 hx1 ⟨a.1, ⟨a.2.1.castSucc, a.2.2⟩⟩
  have he : (exactCoarsePrefixCell schedule x hx0 hx1 a).length = g.mesh a.2.1.val := by
    simp only [exactCoarsePrefixCell, coarseInclusion, intervalView, rootAddressView,
      descendantView_length, Fin.val_castSucc]
    rfl
  refine ⟨hb.1, schedule.hF_pos.trans hf, hf, ?_, ?_⟩
  · rw [he]; exact hm
  · rw [he]; exact hl

def exactCoarsePrefixProgram (a : ExactCoarsePrefixAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) (g0 g1 : Fin schedule.common.J → ExactControllerValue data) :
    ScoreProgram (Fin data.d) (CoarsePrefixResult schedule.common.J (Fin data.d)) :=
  let cell := exactCoarsePrefixCell schedule x hx0 hx1 a
  coarsePrefixProgram cell.left cell.length z (1 / schedule.common.L2 ^ 2)
    (schedule.tolerance cell.length) schedule.common.L2⁻¹ schedule.common.J g0 g1

theorem exactCoarsePrefix_query_domain (a : ExactCoarsePrefixAddress schedule x hx0 hx1)
    (z : ExactControllerValue data) (g0 g1 : Fin schedule.common.J → ExactControllerValue data)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data) (e : ScoreEvent (Fin data.d))
    (he : e ∈ (run score (exactCoarsePrefixProgram schedule x hx0 hx1 a z g0 g1)).2) :
    e.1.time ∈ Set.Icc schedule.common.uMin schedule.common.uMax ∧
      e.1.variance ∈ Set.Icc data.delta schedule.common.T := by
  obtain ⟨hs, hh, _, _, hu⟩ := exactCoarsePrefixCell_geometry schedule x hx0 hx1 a
  have ht := coarsePrefix_query_time score _ _ z _ _ _ _ g0 g1 e he
  have htime : e.1.time ∈ Set.Icc schedule.common.uMin schedule.common.uMax := by
    rcases ht with ht | ht <;> rw [ht] <;> constructor <;> linarith
  exact ⟨htime, schedule.common.noiseVariance_mem htime⟩

end SqrtDiffusion.Algorithm
