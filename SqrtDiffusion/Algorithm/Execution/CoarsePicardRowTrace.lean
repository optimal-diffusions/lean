import SqrtDiffusion.Algorithm.Execution.CoarseRowReach

/-! # Exact raw slices of all reached coarse rows

Every earlier accepted block has its full physical cost. The current nodal row
is retained even if its auxiliary block subsequently rejects. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (eps L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem coarseLoop_row_slice (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) (k : ℕ)
    (hk : k < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2.length) :
    ((run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).2.drop
      (k*coarseRoundAllowance J)).take (J^2) =
      coarseRoundEvents hJ s h z m score (coarseStoredAdvance hJ s h z m score k previous) := by
  induction n generalizing previous k with
  | zero => simp [coarseLoopProgram, run] at hk
  | succ n ih =>
    rw [run_coarseLoop_succ] at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i ha
      rw [ite_eq_left ha]
      cases k with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, coarseStoredAdvance]
        rw [← coarseRoundEvents_length hJ s h z m score previous, List.take_left]
      | succ k =>
        have ht : k < (run score (coarseLoopProgram hJ s h Cstar z m eps L n
            (fun i => gs i.succ) (some (coarseRoundValues hJ s h z m score previous)))).1.2.2.length := by
          simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
        have hb := coarseAuxBlockProgram_replies_count hJ s h Cstar z m eps L
          (coarseRoundValues hJ s h z m score previous) (gs 0) (run_replies score _)
        have hcost : (coarseRoundEvents hJ s h z m score previous ++
            (run score (coarseAuxBlockProgram hJ s h Cstar z m eps L
              (coarseRoundValues hJ s h z m score previous) (gs 0))).2).length =
            coarseRoundAllowance J := by
          rw [List.length_append, coarseRoundEvents_length, hb.1, hb.2.2 ha]
          rfl
        rw [← List.append_assoc]
        have he : (k+1)*coarseRoundAllowance J = coarseRoundAllowance J+k*coarseRoundAllowance J := by simp only [Nat.add_mul, Nat.one_mul]; omega
        rw [he, ← List.drop_drop, ← hcost, List.drop_append_length, hcost]
        exact ih _ _ k ht
    · rename_i ha
      rw [ite_eq_right ha]
      have hk0 : k = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using hk
      subst k
      simp only [Nat.zero_mul, List.drop_zero, coarseStoredAdvance]
      rw [← coarseRoundEvents_length hJ s h z m score previous, List.take_left]

variable (ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

omit m in
theorem coarsePrecorrector_row_reached_iff (k : ℕ) :
    k < (run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).1.2.2.2.2.length ↔
      k < J ∧ (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).1.isReady = true ∧
        ∀ i : Fin J, i.val < k →
          (coarsePotentialRoundRecord hJ s h Cstar z (Oracle.normalizedField score s z)
            eps L score gs none i).2.1 = true := by
  rw [run_coarsePrecorrectorProgram]
  dsimp only
  split
  · rename_i ha
    rw [run_coarsePrefix_cache, coarseLoop_row_reached_iff]
    simp only [ha, true_and]
  · rename_i ha
    simp [ha]

omit m in
theorem coarsePrecorrector_row_slice (k : ℕ)
    (hk : k < (run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).1.2.2.2.2.length) :
    ((run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).2.drop
      (2+2*J+k*coarseRoundAllowance J)).take (J^2) =
      coarseRoundEvents hJ s h z (Oracle.normalizedField score s z) score
        (coarseStoredRecurrence hJ s h z (Oracle.normalizedField score s z) score k) := by
  have hp := (coarsePrecorrector_row_reached_iff hJ s h Cstar z eps L score ell g0 g1 gs k).mp hk
  have hcost : (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).2.length = 2+2*J := by
    rw [coarsePrefix_run_count]
    exact CoarsePrefixResult.queryCount_of_ready _ hp.2.1
  rw [run_coarsePrecorrectorProgram] at hk ⊢
  dsimp only at hk ⊢
  rw [ite_eq_left hp.2.1, run_coarsePrefix_cache] at hk ⊢
  rw [← List.drop_drop, ← hcost, List.drop_append_length]
  have he := coarseLoop_row_slice hJ s h Cstar z (Oracle.normalizedField score s z)
    eps L score J gs none k hk
  have ha := coarseStoredAdvance_recurrence hJ s h z (Oracle.normalizedField score s z) score k 0
  simpa only [Nat.zero_add] using he.trans (congrArg (coarseRoundEvents hJ s h z
    (Oracle.normalizedField score s z) score) ha)

end SqrtDiffusion.Algorithm.Execution
