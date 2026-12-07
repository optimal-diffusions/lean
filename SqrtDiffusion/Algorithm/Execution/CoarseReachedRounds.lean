import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryRecords
import SqrtDiffusion.Algorithm.Execution.CoarseLoopMeasurable

/-! # Each reached round is the actual untested Picard iteration at its original index -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

def coarsePotentialRoundRecord {n : ℕ}
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    (i : Fin n) : CoarseRoundRecord J ι :=
  let values := coarseRoundValues hJ s h z m score
    (coarseStoredAdvance hJ s h z m score i.val previous)
  (values, (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values (gs i))).1)

theorem run_coarseLoop_mem (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    {rr : CoarseRoundRecord J ι}
    (hr : rr ∈ (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.2) :
    ∃ i : Fin n, rr = coarsePotentialRoundRecord hJ s h Cstar z m δ L score gs previous i := by
  induction n generalizing previous with
  | zero => simp [coarseLoopProgram, run] at hr
  | succ n ih =>
    rw [run_coarseLoop_succ] at hr
    dsimp only at hr
    split at hr
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := ih _ _ hr
        exact ⟨i.succ, hi⟩
    · simp only [List.mem_singleton] at hr
      subst rr
      exact ⟨0, rfl⟩

/-- Position k is the original kth round, even when complete stored records coincide. -/
theorem run_coarseLoop_record_prefix (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.2 =
      (List.ofFn (coarsePotentialRoundRecord hJ s h Cstar z m δ L score gs previous)).take
        (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.2.length := by
  induction n generalizing previous with
  | zero => rfl
  | succ n ih =>
    rw [run_coarseLoop_succ]
    dsimp only
    split
    · simp only [List.length_cons, List.ofFn_succ, List.take_succ_cons]
      exact congrArg (List.cons _) (ih _ _)
    · simp [coarsePotentialRoundRecord, coarseStoredAdvance]

/-- An arbitrary raw-reply record at position k really used the kth seed block. -/
theorem coarseLoop_replies_block_indexed (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    {r : CoarseLoopResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseLoopProgram hJ s h Cstar z m δ L n gs previous) r trace) :
    ∀ j : Fin r.2.2.length, ∃ i : Fin n, i.val = j.val ∧ ∃ t,
      Replies (coarseAuxBlockProgram hJ s h Cstar z m δ L (r.2.2.get j).1 (gs i))
        (r.2.2.get j).2 t := by
  induction n generalizing previous r trace with
  | zero =>
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    intro j; exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨values, tn, tr, _, hrest, _⟩ := (replies_bind_iff _ _ _ _).mp hr
    obtain ⟨block, tb, tt, hb, htail, _⟩ := (replies_bind_iff _ _ _ _).mp hrest
    by_cases ha : block.1 = true
    · simp only [ha, ite_true] at htail
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp htail
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact ⟨0, rfl, tb, hb⟩
      · obtain ⟨i, hi, t, hti⟩ := ih _ _ ht k
        exact ⟨i.succ, by simpa using hi, t, hti⟩
    · simp only [ha] at htail
      obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp htail
      intro j
      refine Fin.cases ?_ (fun k => Fin.elim0 k) j
      exact ⟨0, rfl, tb, hb⟩

theorem finishCoarsePrefix_cache {N : ℕ} (ell v : ℝ)
    (r0 r1 : Tests.ExactMomentRun (ι := ι) N) :
    (finishCoarsePrefix z m v L ell r0 r1).cache = m := by
  unfold finishCoarsePrefix
  split
  · dsimp only
    split <;> rfl
  · rfl

omit hJ Cstar m in
theorem run_coarsePrefix_cache (ell : ℝ) (g0 g1 : Fin J → E) :
    (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.cache =
      Oracle.normalizedField score s z := by
  rw [run_coarsePrefixProgram]
  split
  · exact finishCoarsePrefix_cache _ _ _ _ _ _ _
  · rfl

omit m in
theorem run_coarsePrecorrectorProgram (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) =
      let pr := run score (coarsePrefixProgram s h z δ L ell J g0 g1)
      if pr.1.isReady then
        let tail := run score (coarseLoopProgram hJ s h Cstar z pr.1.cache δ L J gs none)
        ((pr.1, pr.1.usedSeeds g0 g1, tail.1), pr.2 ++ tail.2)
      else ((pr.1, pr.1.usedSeeds g0 g1, (false, none, [])), pr.2) := by
  simp only [coarsePrecorrectorProgram, run_bind]
  split <;> simp only [run_map, run, List.append_nil]

omit m in
theorem run_coarsePrecorrector_prefix (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1.1 =
      (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1 := by
  rw [run_coarsePrecorrectorProgram]
  dsimp only
  split <;> rfl

omit m in
theorem run_coarsePrecorrector_source (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) (u : ℝ)
    (hp : (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1.2.2.1 = true) :
    let r := (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1
    coarseStoredEval hJ s h z r.1.cache r.2.2.2.1 u =
      directCoarseFieldPredictor hJ s h z (Oracle.normalizedField score) u := by
  rw [run_coarsePrecorrectorProgram] at hp ⊢
  dsimp only at hp ⊢
  split at hp
  · rename_i ha
    simp only [ha, ite_true]
    rw [run_coarseLoop_prepared hJ s h Cstar z _ δ L score J gs none hp]
    change coarseStoredEval hJ s h z (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.cache
      (coarseStoredAdvance hJ s h z (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.cache score J
        (coarseStoredRecurrence hJ s h z (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.cache score 0)) u = _
    rw [coarseStoredAdvance_recurrence, Nat.zero_add, run_coarsePrefix_cache]
    exact congrFun (coarseStoredRecurrence_eq_picard hJ s h z _ score J) u
  · simp at hp

end SqrtDiffusion.Algorithm.Execution
