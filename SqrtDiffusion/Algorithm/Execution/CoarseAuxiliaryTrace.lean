import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySlots

/-! # Complete actual auxiliary traces at their original raw offsets -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}

private theorem fixedSlice_append {X : Type*} (xs ys : List X) (o n : ℕ)
    (ho : o+n ≤ xs.length) : ((xs++ys).drop o).take n = (xs.drop o).take n := by
  rw [List.drop_append, List.take_append]
  have hn : n ≤ (xs.drop o).length := by rw [List.length_drop]; omega
  rw [Nat.sub_eq_zero_of_le hn]
  simp

variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (eps L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem coarseAuxBlock_slice_append (values : CoarseArray J ι)
    (gs : Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (l : Fin (2*J^2))
    (hl : l.val < (run score (coarseAuxBlockProgram hJ s h Cstar z m eps L values gs)).1.2.length)
    (tail : List (ScoreEvent ι)) :
    (((run score (coarseAuxBlockProgram hJ s h Cstar z m eps L values gs)).2 ++ tail).drop
      (l.val*(J+1))).take (J+1) =
      (run score (coarseAuxTestProgram hJ s h Cstar z m eps values
        ((coarseAuxOrdinal J).symm l) (gs ((coarseAuxOrdinal J).symm l)))).2 := by
  rw [fixedSlice_append]
  · exact run_untilReject_slice score (coarseAuxAccept L) (2*J^2) (J+1) _
      (fun _ => coarseAuxTestProgram_exactCalls _ _ _ _ _ _ _ _ _ _) l hl
  · have hc := (coarseAuxBlockProgram_replies_count hJ s h Cstar z m eps L values gs
      (run_replies score _)).1
    rw [hc]
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (J+1) hl

private theorem drop_coarseRoundEvents (previous : CoarseStored J ι) (tail : List (ScoreEvent ι)) :
    (coarseRoundEvents hJ s h z m score previous ++ tail).drop (J^2) = tail := by
  simpa only [coarseRoundEvents_length] using
    (List.drop_append_length (l₁ := coarseRoundEvents hJ s h z m score previous) (l₂ := tail))

theorem coarseLoop_aux_slice (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) (k : Fin n) (l : Fin (2*J^2))
    (hk : k.val < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2.length)
    (hl : l.val < (coarsePotentialRoundRecord hJ s h Cstar z m eps L score gs previous k).2.2.length) :
    ((run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).2.drop
      (k.val*coarseRoundAllowance J+J^2+l.val*(J+1))).take (J+1) =
      (run score (coarseAuxTestProgram hJ s h Cstar z m eps
        (coarsePotentialRoundRecord hJ s h Cstar z m eps L score gs previous k).1
          ((coarseAuxOrdinal J).symm l) (gs k ((coarseAuxOrdinal J).symm l)))).2 := by
  induction n generalizing previous with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [run_coarseLoop_succ] at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i ha
      rw [ite_eq_left ha]
      revert hl hk
      refine Fin.cases (fun hl hk => ?_) (fun k hl hk => ?_) k
      · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        rw [← List.drop_drop, drop_coarseRoundEvents]
        simpa only [coarsePotentialRoundRecord, Fin.val_zero, coarseStoredAdvance] using
          coarseAuxBlock_slice_append hJ s h Cstar z m eps L score
            (coarseRoundValues hJ s h z m score previous) (gs 0) l
            (by simpa only [coarsePotentialRoundRecord, Fin.val_zero, coarseStoredAdvance] using hl) _
      · have hb := coarseAuxBlockProgram_replies_count hJ s h Cstar z m eps L
          (coarseRoundValues hJ s h z m score previous) (gs 0) (run_replies score _)
        have hc : (coarseRoundEvents hJ s h z m score previous ++
            (run score (coarseAuxBlockProgram hJ s h Cstar z m eps L
              (coarseRoundValues hJ s h z m score previous) (gs 0))).2).length = coarseRoundAllowance J := by
          rw [List.length_append, coarseRoundEvents_length, hb.1, hb.2.2 ha]
          rfl
        rw [← List.append_assoc]
        have he : k.succ.val*coarseRoundAllowance J+J^2+l.val*(J+1) =
            coarseRoundAllowance J+(k.val*coarseRoundAllowance J+J^2+l.val*(J+1)) := by
          simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
        rw [he, ← List.drop_drop, ← hc, List.drop_append_length, hc]
        exact ih (fun i => gs i.succ) _ k
          (by simpa only [Fin.val_succ, List.length_cons, Nat.succ_lt_succ_iff] using hk) hl
    · rename_i ha
      rw [ite_eq_right ha]
      have hk0 : k = 0 := by apply Fin.ext; simpa only [List.length_singleton, Nat.lt_one_iff, Fin.val_zero] using hk
      subst k
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [← List.drop_drop, drop_coarseRoundEvents]
      simpa only [List.append_nil, coarsePotentialRoundRecord, Fin.val_zero, coarseStoredAdvance] using
        coarseAuxBlock_slice_append hJ s h Cstar z m eps L score
          (coarseRoundValues hJ s h z m score previous) (gs 0) l
          (by simpa only [coarsePotentialRoundRecord, Fin.val_zero, coarseStoredAdvance] using hl) []

omit m in
theorem coarsePrecorrector_aux_slice (ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
    (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (k : Fin J) (l : Fin (2*J^2))
    (hk : k.val < (run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).1.2.2.2.2.length)
    (hl : l.val < (coarsePotentialRoundRecord hJ s h Cstar z (Oracle.normalizedField score s z)
      eps L score gs none k).2.2.length) :
    ((run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).2.drop
      (coarseAuxOffset J k.val l.val)).take (J+1) =
      (run score (coarseAuxTestProgram hJ s h Cstar z (Oracle.normalizedField score s z) eps
        (coarsePotentialRoundRecord hJ s h Cstar z (Oracle.normalizedField score s z)
          eps L score gs none k).1 ((coarseAuxOrdinal J).symm l) (gs k ((coarseAuxOrdinal J).symm l)))).2 := by
  have hp := (coarsePrecorrector_row_reached_iff hJ s h Cstar z eps L score ell g0 g1 gs k.val).mp hk
  have hc : (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).2.length = 2+2*J := by
    rw [coarsePrefix_run_count]
    exact CoarsePrefixResult.queryCount_of_ready _ hp.2.1
  rw [run_coarsePrecorrectorProgram] at hk ⊢
  dsimp only at hk ⊢
  rw [ite_eq_left hp.2.1, run_coarsePrefix_cache] at hk ⊢
  rw [coarseAuxOffset, show 2+2*J+k.val*coarseRoundAllowance J+J^2+l.val*(J+1) =
    (2+2*J)+(k.val*coarseRoundAllowance J+J^2+l.val*(J+1)) by omega,
    ← List.drop_drop, ← hc, List.drop_append_length]
  exact coarseLoop_aux_slice hJ s h Cstar z (Oracle.normalizedField score s z) eps L score J gs none k l hk hl

end SqrtDiffusion.Algorithm.Execution
