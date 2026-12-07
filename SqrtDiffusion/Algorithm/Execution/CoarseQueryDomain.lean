import SqrtDiffusion.Algorithm.Execution.CoarseNoninterference
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixDomain

/-! # Every actually executed coarse query lies in the original node/test time domain -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor Set
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem run_untilReject_trace_forall {X : Type v} (score : ℝ → E → E) (accept : X → Bool)
    (n : ℕ) (p : Fin n → ScoreProgram ι X) (P : ScoreEvent ι → Prop)
    (hp : ∀ i e, e ∈ (run score (p i)).2 → P e) :
    ∀ e ∈ (run score (untilReject accept n p)).2, P e := by
  induction n with
  | zero => simp [untilReject, run]
  | succ n ih =>
    intro e he
    rw [run_untilReject_succ] at he
    dsimp only at he
    split at he
    · rcases List.mem_append.mp he with hhead | htail
      · exact hp 0 e hhead
      · exact ih (fun i => p i.succ) (fun i => hp i.succ) e htail
    · exact hp 0 e he

variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

omit z m Cstar δ L score in
theorem coarseNode_time (hh : 0 < h) (i j : Fin J) :
    coarseNode hJ s h i j ∈ Icc (s + directCoarseStartup J h) (s + h) := by
  have hp : coarseNode hJ s h i j ∈ directCoarsePanel J s h i :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le j
  rw [← iUnion_directCoarsePanel hJ s hh]
  exact mem_iUnion.mpr ⟨i, hp⟩

omit Cstar δ L in
theorem run_coarseRound_query_time (hh : 0 < h) (previous : CoarseStored J ι)
    (e : ScoreEvent ι) (he : e ∈ (run score (coarseRoundProgram hJ s h z m previous)).2) :
    e.1.time ∈ Icc (s + directCoarseStartup J h) (s + h) := by
  rw [run_coarseRoundProgram] at he
  obtain ⟨row, hrow, hmem⟩ := List.mem_flatten.mp he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  exact coarseNode_time hJ s h hh i j

omit L in
theorem run_coarseAuxTest_query_time (values : CoarseArray J ι) (k : Posterior.HullIndex J)
    (gs : Fin J → E) (e : ScoreEvent ι)
    (he : e ∈ (run score (coarseAuxTestProgram hJ s h Cstar z m δ values k gs)).2) :
    e.1.time = s + 3 * h := by
  simp only [coarseAuxTestProgram, run_map, run_momentProgram] at he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl

theorem run_coarseAuxBlock_query_time (values : CoarseArray J ι)
    (gs : Posterior.HullIndex J → Fin J → E) (e : ScoreEvent ι)
    (he : e ∈ (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).2) :
    e.1.time = s + 3 * h :=
  run_untilReject_trace_forall score (coarseAuxAccept L) (2 * J ^ 2) _
    (fun e => e.1.time = s + 3 * h)
    (fun _ e he => run_coarseAuxTest_query_time hJ s h Cstar z m δ score values _ _ e he) e he

theorem run_coarseLoop_query_time (hh : 0 < h) (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    (e : ScoreEvent ι) (he : e ∈ (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).2) :
    e.1.time = s + 3 * h ∨ e.1.time ∈ Icc (s + directCoarseStartup J h) (s + h) := by
  induction n generalizing previous with
  | zero => simp [coarseLoopProgram, run] at he
  | succ n ih =>
    rw [run_coarseLoop_succ] at he
    dsimp only at he
    split at he
    · rcases List.mem_append.mp he with hn | he
      · exact Or.inr (run_coarseRound_query_time hJ s h z m score hh previous e (by
          simpa only [run_coarseRoundProgram] using hn))
      · rcases List.mem_append.mp he with ha | ht
        · exact Or.inl (run_coarseAuxBlock_query_time hJ s h Cstar z m δ L score _ _ e ha)
        · exact ih _ _ ht
    · rcases List.mem_append.mp he with hn | ha
      · exact Or.inr (run_coarseRound_query_time hJ s h z m score hh previous e (by
          simpa only [run_coarseRoundProgram] using hn))
      · exact Or.inl (run_coarseAuxBlock_query_time hJ s h Cstar z m δ L score _ _ e ha)

omit m in
theorem run_coarsePrecorrector_query_time (hh : 0 < h) (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) (e : ScoreEvent ι)
    (he : e ∈ (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).2) :
    e.1.time = s ∨ e.1.time = s + 3 * h ∨
      e.1.time ∈ Icc (s + directCoarseStartup J h) (s + h) := by
  rw [run_coarsePrecorrectorProgram] at he
  dsimp only at he
  split at he
  · rcases List.mem_append.mp he with hp | ht
    · rcases coarsePrefix_query_time score s h z δ L ell J g0 g1 e hp with hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (run_coarseLoop_query_time hJ s h Cstar z _ δ L score hh J gs none e ht)
  · rcases coarsePrefix_query_time score s h z δ L ell J g0 g1 e he with hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)

end SqrtDiffusion.Algorithm.Execution
