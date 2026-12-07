import SqrtDiffusion.Algorithm.Execution.FiniteListRowMajor

/-! # Fixed-width rows retain every original position -/
namespace SqrtDiffusion.Algorithm.Execution
variable {X : Type*}

theorem finiteList_rectangular_length {m n : ℕ} (f : Fin m → Fin n → X) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.length = m*n := by
  simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]

theorem finiteList_rectangular_row {m n : ℕ} (f : Fin m → Fin n → X) (k : Fin m) :
    (((List.ofFn fun i => List.ofFn (f i)).flatten).drop (k.val*n)).take n =
      List.ofFn (f k) := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.val_zero, zero_mul, List.drop_zero, List.ofFn_succ, List.flatten_cons]
      simpa only [List.length_ofFn] using (List.take_append_length
        (l₁ := List.ofFn (f 0)) (l₂ := (List.ofFn fun i => List.ofFn (f i.succ)).flatten))
    · simp only [Fin.val_succ, List.ofFn_succ, List.flatten_cons]
      rw [List.drop_append]
      have hn : n ≤ (k.val+1)*n := by simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [List.drop_eq_nil_of_le (by simpa only [List.length_ofFn] using hn), List.nil_append]
      simp only [List.length_ofFn]
      have he : (k.val+1)*n-n = k.val*n := by simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [he]
      exact ih (fun i => f i.succ) k

theorem finiteList_rectangular_row_absent {m n k : ℕ} (f : Fin m → Fin n → X)
    (hk : m ≤ k) :
    (((List.ofFn fun i => List.ofFn (f i)).flatten).drop (k*n)).take n = [] := by
  rw [List.drop_eq_nil_of_le (by rw [finiteList_rectangular_length]; exact Nat.mul_le_mul_right n hk)]
  exact List.take_nil

theorem finiteList_rectangular_rows_recover {m n : ℕ} (f : Fin m → Fin n → X) :
    (List.ofFn fun k : Fin m =>
      (((List.ofFn fun i => List.ofFn (f i)).flatten).drop (k.val*n)).take n).flatten =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  simp only [finiteList_rectangular_row]

end SqrtDiffusion.Algorithm.Execution
