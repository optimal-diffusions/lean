import SqrtDiffusion.Algorithm.Execution.CoarseLoopProgram

/-! # Physical call counts from actually returned coarse records -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Computed from the actual record, not a supplied execution-cost field. -/
def coarseRecordsCost {J : ℕ} : List (CoarseRoundRecord J ι) → ℕ
  | [] => 0
  | r :: rs => J ^ 2 + r.2.2.length * (J + 1) + coarseRecordsCost rs

variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)

theorem coarseLoopProgram_replies_count (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    {r : CoarseLoopResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseLoopProgram hJ s h Cstar z m δ L n gs previous) r trace) :
    trace.length = coarseRecordsCost r.2.2 ∧ r.2.2.length ≤ n ∧
      (r.1 = true → trace.length = n * coarseRoundAllowance J ∧ r.2.2.length = n) := by
  induction n generalizing previous r trace with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp [coarseRecordsCost]
  | succ n ih =>
    obtain ⟨values, tn, tr, hn, hrest, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    obtain ⟨block, tb, tt, hb, htail, rfl⟩ := (replies_bind_iff _ _ _ _).mp hrest
    have hnc := (coarseRoundProgram_exactCalls hJ s h z m previous).replies_length hn
    obtain ⟨hbc, _, hfull⟩ := coarseAuxBlockProgram_replies_count hJ s h Cstar z m δ L values (gs 0) hb
    by_cases ha : block.1 = true
    · simp only [ha, ite_true] at htail
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp htail
      obtain ⟨hc, hlen, hpass⟩ := ih _ _ ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hnc, hbc, hc, coarseRecordsCost]
        omega
      · simp only [List.length_cons]; omega
      · intro hp
        obtain ⟨htc, htl⟩ := hpass hp
        constructor
        · simp only [List.length_append, hnc, hbc, hfull ha, htc]
          simp [coarseRoundAllowance, Nat.succ_mul]
          ring
        · simp [htl]
    · simp only [ha] at htail
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp htail
      simp [List.length_append, hnc, hbc, coarseRecordsCost]

/-- The first rejected round and test are read from the actual final record. -/
theorem coarseLoopProgram_rejection_count (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    {r : CoarseLoopResult J ι} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseLoopProgram hJ s h Cstar z m δ L n gs previous) r trace)
    (hf : r.1 = false) :
    ∃ k l before last, k < n ∧ l < 2 * J ^ 2 ∧ before.length = k ∧
      r.2.2 = before ++ [last] ∧ last.2.1 = false ∧ last.2.2.length = l + 1 ∧
      trace.length = k * coarseRoundAllowance J + J ^ 2 + (l + 1) * (J + 1) := by
  induction n generalizing previous r trace with
  | zero =>
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    simp at hf
  | succ n ih =>
    obtain ⟨values, tn, tr, hn, hrest, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    obtain ⟨block, tb, tt, hb, htail, rfl⟩ := (replies_bind_iff _ _ _ _).mp hrest
    have hnc := (coarseRoundProgram_exactCalls hJ s h z m previous).replies_length hn
    obtain ⟨hbc, hbound, hfull⟩ := coarseAuxBlockProgram_replies_count hJ s h Cstar z m δ L values (gs 0) hb
    by_cases ha : block.1 = true
    · simp only [ha, ite_true] at htail
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp htail
      obtain ⟨k, l, before, last, hk, hl, hbl, hrs, hlf, hll, htc⟩ := ih _ _ ht hf
      refine ⟨k + 1, l, (values, block) :: before, last, by omega, hl, ?_, ?_, hlf, hll, ?_⟩
      · simp [hbl]
      · simp [hrs]
      · simp only [List.length_append, hnc, hbc, hfull ha, htc]
        simp only [coarseRoundAllowance]
        ring
    · simp only [ha] at htail
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp htail
      have haf : block.1 = false := Bool.eq_false_iff.mpr ha
      have hp := untilReject_replies_nonempty _ _ _ hb haf
      refine ⟨0, block.2.length - 1, [], (values, block), by omega, by omega, rfl, rfl, haf, by change block.2.length = block.2.length - 1 + 1; omega, ?_⟩
      simp only [List.length_append, List.length_nil, add_zero, hnc, hbc, zero_mul, zero_add]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ block.2.length)]

omit m in
theorem coarsePrecorrector_prefix_length (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E)
    {trace : List (ScoreEvent ι)} {tail : ScoreProgram ι (CoarsePreparedResult J ι)}
    (hr : Prefix (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) trace tail) :
    trace.length ≤ coarsePreparedAllowance J :=
  (coarsePrecorrectorProgram_atMost hJ s h Cstar z δ L ell g0 g1 gs).prefix_length_le hr

omit m in
theorem coarsePrecorrector_forced_return (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E)
    {trace : List (ScoreEvent ι)} {tail : ScoreProgram ι (CoarsePreparedResult J ι)}
    (hr : Prefix (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) trace tail)
    (hlen : trace.length = coarsePreparedAllowance J) : ∃ r, tail = .done r :=
  (coarsePrecorrectorProgram_atMost hJ s h Cstar z δ L ell g0 g1 gs).prefix_done hr hlen

end SqrtDiffusion.Algorithm.Execution
