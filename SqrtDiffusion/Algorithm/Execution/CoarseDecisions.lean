import SqrtDiffusion.Algorithm.Execution.CoarseFalseContainment
import SqrtDiffusion.Algorithm.Execution.ShortCircuitDecisions

/-! # Soundness and completeness concern the actual reached decisions -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram Set
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- All and only the retained auxiliary decisions determine the loop's Boolean. -/
theorem run_coarseLoop_pass_iff (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    let r := (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1
    r.1 = true ↔ ∀ rr ∈ r.2.2, ∀ a ∈ rr.2.2, coarseAuxAccept L a = true := by
  induction n generalizing previous with
  | zero => simp [coarseLoopProgram, run]
  | succ n ih =>
    rw [run_coarseLoop_succ]
    dsimp only
    have hb := untilReject_replies_pass_iff (coarseAuxAccept L) (2 * J ^ 2)
      (fun l => coarseAuxTestProgram hJ s h Cstar z m δ
        (coarseRoundValues hJ s h z m score previous) ((coarseAuxOrdinal J).symm l)
        (gs 0 ((coarseAuxOrdinal J).symm l)))
      (run_replies score (coarseAuxBlockProgram hJ s h Cstar z m δ L
        (coarseRoundValues hJ s h z m score previous) (gs 0)))
    split
    · rename_i ha
      rw [show (∀ rr ∈ (coarseRoundValues hJ s h z m score previous,
          (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L
            (coarseRoundValues hJ s h z m score previous) (gs 0))).1) ::
            (run score (coarseLoopProgram hJ s h Cstar z m δ L n (fun i => gs i.succ)
              (some (coarseRoundValues hJ s h z m score previous)))).1.2.2,
          ∀ a ∈ rr.2.2, coarseAuxAccept L a = true) ↔
          (∀ rr ∈ (run score (coarseLoopProgram hJ s h Cstar z m δ L n (fun i => gs i.succ)
              (some (coarseRoundValues hJ s h z m score previous)))).1.2.2,
            ∀ a ∈ rr.2.2, coarseAuxAccept L a = true) from by
        simp only [List.forall_mem_cons]
        exact and_iff_right (hb.mp ha)]
      exact ih (fun i => gs i.succ) (some (coarseRoundValues hJ s h z m score previous))
    · rename_i ha
      simp only [Bool.false_eq_true, List.mem_singleton, forall_eq, false_iff]
      exact fun hall => ha (hb.mpr hall)

omit m in
theorem run_coarsePrecorrector_pass_iff (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    let r := (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1
    r.2.2.1 = true ↔ r.1.isReady = true ∧
      ∀ rr ∈ r.2.2.2.2, ∀ a ∈ rr.2.2, coarseAuxAccept L a = true := by
  rw [run_coarsePrecorrectorProgram]
  dsimp only
  split
  · rename_i ha
    simpa [ha] using run_coarseLoop_pass_iff hJ s h Cstar z _ δ L score J gs none
  · rename_i ha
    simp [ha]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

omit hJ Cstar m δ score in
theorem coarseFalseReached_aux_soundness (ell : ℝ) (r : CoarsePreparedResult J ι)
    (hg : ¬ CoarseFalseReached prior s h z L ell r)
    {rr : CoarseRoundRecord J ι} (hrr : rr ∈ r.2.2.2.2)
    {a : CoarseAuxRecord J ι} (ha : a ∈ rr.2.2) (hpass : a.2.2.2.momentStatistic ≤ L) :
    coarseAuxFrobenius prior s h z a.2.1 ≤ 3 * L := by
  by_contra hf
  exact hg (Or.inr ⟨rr, hrr, a, ha, Or.inl ⟨hpass, lt_of_not_ge hf⟩⟩)

variable {H : Type v} [MeasurableSpace H]

omit m score z [MeasurableSpace H] in
theorem coarseHistory_prepared_soundness (ell : ℝ) (z : H → E) (q : H × CoarseSeed J ι)
    (hg : q ∉ coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z)
    (hp : (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1.2.2.1 = true) :
    prefixF0 prior s (z q.1) ≤ 3 * L ∧ prefixF1 prior s h (z q.1) ≤ 3 * L ∧
      Tests.exactMixedTimeJeffreys prior s (z q.1) (Real.exp (3 * h)) ≤ 2 * ell ∧
      ∀ rr ∈ (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1.2.2.2.2,
        ∀ a ∈ rr.2.2, coarseAuxFrobenius prior s h (z q.1) a.2.1 ≤ 3 * L := by
  have hflags := (run_coarsePrecorrector_pass_iff hJ s h Cstar (z q.1) δ L
    (exactVarianceScore prior) ell q.2.1.1 q.2.1.2 (fun i k => q.2.2 (i, k))).mp hp
  have hg' : ¬ CoarseFalseReached prior s h (z q.1) L ell
      (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1 := hg
  obtain ⟨h0, h1, hd⟩ := falseReached_soundness _ _ _ _ _ _ (fun a => hg' (Or.inl a)) hflags.1
  refine ⟨h0, h1, hd, ?_⟩
  intro rr hrr a ha
  exact coarseFalseReached_aux_soundness s h (z q.1) L prior ell _ hg' hrr ha
    (of_decide_eq_true (hflags.2 rr hrr a ha))

omit m score z [MeasurableSpace H] in
theorem coarseHistory_completeness (ell : ℝ) (z : H → E) (q : H × CoarseSeed J ι)
    (hg : q ∉ coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z)
    (h0 : prefixF0 prior s (z q.1) ≤ L / 4) (h1 : prefixF1 prior s h (z q.1) ≤ L / 4)
    (hd : Tests.exactMixedTimeJeffreys prior s (z q.1) (Real.exp (3 * h)) ≤ ell / 2)
    (haux : ∀ k : Fin J × Posterior.HullIndex J,
      coarseAuxFrobenius prior s h (z q.1) (coarsePotentialPoint hJ prior s h Cstar (z q.1) k) ≤ L / 4) :
    (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1.2.2.1 = true := by
  have hg' : ¬ CoarseFalseReached prior s h (z q.1) L ell
      (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1 := hg
  apply (run_coarsePrecorrector_pass_iff hJ s h Cstar (z q.1) δ L
    (exactVarianceScore prior) ell q.2.1.1 q.2.1.2 (fun i k => q.2.2 (i, k))).mpr
  refine ⟨falseReached_completeness _ _ _ _ _ _ (fun a => hg' (Or.inl a)) h0 h1 hd, ?_⟩
  intro rr hrr a ha
  have hf : coarseAuxFrobenius prior s h (z q.1) a.2.1 ≤ L / 4 := by
    obtain ⟨k, he⟩ := run_coarsePrecorrector_aux_mem hJ prior s h Cstar (z q.1)
      δ L ell q.2.1.1 q.2.1.2 (fun i k => q.2.2 (i, k)) hrr ha
    simpa only [he] using haux k
  apply decide_eq_true
  by_contra hn
  exact hg' (Or.inr ⟨rr, hrr, a, ha, Or.inr ⟨lt_of_not_ge hn, hf⟩⟩)

end SqrtDiffusion.Algorithm.Execution
