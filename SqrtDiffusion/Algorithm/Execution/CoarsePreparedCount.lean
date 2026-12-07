import SqrtDiffusion.Algorithm.Execution.CoarseLoopCount

/-! # Exact physical counts for every coarse pre-corrector return stage -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (δ L ell : ℝ)
variable (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

omit [Fintype ι] in
theorem CoarsePrefixResult.queryCount_of_ready (pr : CoarsePrefixResult J ι)
    (hp : pr.isReady = true) : pr.queryCount = 2 + 2 * J := by
  cases pr <;> simp_all [CoarsePrefixResult.isReady, CoarsePrefixResult.queryCount, CoarsePrefixResult.startPassed]

theorem coarsePrecorrector_replies_count {r : CoarsePreparedResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) r trace) :
    trace.length = r.1.queryCount + coarseRecordsCost r.2.2.2.2 := by
  obtain ⟨pr, tp, tl, hp, hl, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have hc := coarsePrefix_replies_count _ _ _ _ _ _ _ _ _ _ _ hp
  by_cases ha : pr.isReady = true
  · simp only [ha, ite_true] at hl
    obtain ⟨result, hloop, rfl⟩ := (replies_map_iff _ _ _ _).mp hl
    have hb := (coarseLoopProgram_replies_count hJ s h Cstar z pr.cache δ L J gs none hloop).1
    simp only [List.length_append, hc, hb]
  · simp only [ha] at hl
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hl
    simpa [coarseRecordsCost] using hc

theorem coarsePrecorrector_prepared_count {r : CoarsePreparedResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) r trace)
    (hprepared : r.2.2.1 = true) : trace.length = coarsePreparedAllowance J := by
  obtain ⟨pr, tp, tl, hp, hl, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have hc := coarsePrefix_replies_count _ _ _ _ _ _ _ _ _ _ _ hp
  by_cases ha : pr.isReady = true
  · simp only [ha, ite_true] at hl
    obtain ⟨result, hloop, rfl⟩ := (replies_map_iff _ _ _ _).mp hl
    have hb := ((coarseLoopProgram_replies_count hJ s h Cstar z pr.cache δ L J gs none hloop).2.2 hprepared).1
    simp only [List.length_append, hc, pr.queryCount_of_ready ha, hb, coarsePreparedAllowance]
  · simp only [ha] at hl
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hl
    simp at hprepared

theorem coarsePrecorrector_prefix_rejection {r : CoarsePreparedResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) r trace)
    (hf : r.1.isReady = false) :
    trace.length = r.1.queryCount ∧ r.2.2 = (false, none, []) ∧
      r.2.1 = r.1.usedSeeds g0 g1 := by
  obtain ⟨pr, tp, tl, hp, hl, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have hc := coarsePrefix_replies_count _ _ _ _ _ _ _ _ _ _ _ hp
  by_cases ha : pr.isReady = true
  · simp only [ha, ite_true] at hl
    obtain ⟨result, _, rfl⟩ := (replies_map_iff _ _ _ _).mp hl
    simp only [ha] at hf
    contradiction
  · simp only [ha] at hl
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hl
    simpa using hc

theorem coarsePrecorrector_aux_rejection_count {r : CoarsePreparedResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) r trace)
    (hpready : r.1.isReady = true) (hf : r.2.2.1 = false) :
    ∃ k l before last, k < J ∧ l < 2 * J ^ 2 ∧ before.length = k ∧
      r.2.2.2.2 = before ++ [last] ∧ last.2.1 = false ∧ last.2.2.length = l + 1 ∧
      trace.length = 2 + 2 * J + k * coarseRoundAllowance J + J ^ 2 + (l + 1) * (J + 1) := by
  obtain ⟨pr, tp, tl, hp, hl, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have hc := coarsePrefix_replies_count _ _ _ _ _ _ _ _ _ _ _ hp
  by_cases ha : pr.isReady = true
  · simp only [ha, ite_true] at hl
    obtain ⟨result, hloop, rfl⟩ := (replies_map_iff _ _ _ _).mp hl
    obtain ⟨k, l, before, last, hk, hll, hbl, hrs, hlf, hlen, htc⟩ :=
      coarseLoopProgram_rejection_count hJ s h Cstar z pr.cache δ L J gs none hloop hf
    refine ⟨k, l, before, last, hk, hll, hbl, hrs, hlf, hlen, ?_⟩
    simp only [List.length_append, hc, pr.queryCount_of_ready ha, htc]
    omega
  · simp only [ha] at hl
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hl
    exact (ha hpready).elim

end SqrtDiffusion.Algorithm.Execution
