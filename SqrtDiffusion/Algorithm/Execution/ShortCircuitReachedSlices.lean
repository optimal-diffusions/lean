import SqrtDiffusion.Algorithm.Execution.ShortCircuitRecords

/-! # Original reached positions and complete fixed-cost short-circuit slices

The current test is reached before its acceptance is known. Its entire returned
trace is retained on both acceptance and rejection. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
variable {ι X : Type*}
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (accept : X → Bool)

theorem run_untilReject_reached_iff (n : ℕ) (p : Fin n → ScoreProgram ι X) (k : ℕ) :
    k < (run score (untilReject accept n p)).1.2.length ↔
      k < n ∧ ∀ i : Fin n, i.val < k → accept (run score (p i)).1 = true := by
  induction n generalizing k with
  | zero => simp [untilReject, run]
  | succ n ih =>
    rw [run_untilReject_succ]
    dsimp only
    split
    · rename_i ha
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff]
        rw [ih]
        constructor
        · rintro ⟨hk, hi⟩
          refine ⟨hk, ?_⟩
          intro i
          refine Fin.cases (fun _ => ha) (fun i hi' => hi i (by simpa using hi')) i
        · rintro ⟨hk, hi⟩
          exact ⟨hk, fun i hki => hi i.succ (by simpa using hki)⟩
    · rename_i ha
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.length_singleton, Nat.succ_lt_succ_iff, Nat.not_lt_zero, false_iff, not_and]
        intro _ hi
        exact ha (hi 0 (by simp))

theorem run_untilReject_reached_congr (n k : ℕ) (p q : Fin n → ScoreProgram ι X)
    (he : ∀ i : Fin n, i.val < k → (run score (p i)).1 = (run score (q i)).1) :
    (k < (run score (untilReject accept n p)).1.2.length) ↔
      k < (run score (untilReject accept n q)).1.2.length := by
  rw [run_untilReject_reached_iff, run_untilReject_reached_iff]
  exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun hi => by rw [he i hi])

theorem run_untilReject_record_slot (n : ℕ) (p : Fin n → ScoreProgram ι X) (k : Fin n)
    (hk : k.val < (run score (untilReject accept n p)).1.2.length) :
    (run score (untilReject accept n p)).1.2[k.val]? = some (run score (p k)).1 := by
  rw [run_untilReject_used_prefix, List.getElem?_take_of_lt hk]
  simp

theorem run_untilReject_slice (n m : ℕ) (p : Fin n → ScoreProgram ι X)
    (hp : ∀ i, ExactCalls m (p i)) (k : Fin n)
    (hk : k.val < (run score (untilReject accept n p)).1.2.length) :
    ((run score (untilReject accept n p)).2.drop (k.val*m)).take m = (run score (p k)).2 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [run_untilReject_succ] at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i ha
      rw [ite_eq_left ha]
      revert hk
      refine Fin.cases (fun hk => ?_) (fun j hk => ?_) k
      · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
        rw [← (hp 0).run_length score, List.take_append_length]
      · have hcost := (hp 0).run_length score
        have he : j.succ.val*m = m+j.val*m := by simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
        rw [he, ← List.drop_drop, ← hcost, List.drop_append_length, hcost]
        exact ih (fun i => p i.succ) (fun i => hp i.succ) j
          (by simpa only [Fin.val_succ, List.length_cons, Nat.succ_lt_succ_iff] using hk)
    · rename_i ha
      rw [ite_eq_right ha]
      have hk0 : k = 0 := by apply Fin.ext; simpa only [List.length_singleton, Nat.lt_one_iff, Fin.val_zero] using hk
      subst k
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
      rw [← (hp 0).run_length score, List.take_length]

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
