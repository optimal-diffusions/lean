import SqrtDiffusion.Algorithm.Execution.FiniteListSlices
import Mathlib.Data.List.OfFn

/-! # Original row-major indices in a rectangular finite list -/
namespace SqrtDiffusion.Algorithm.Execution
variable {X : Type*}

theorem finiteList_rowMajor_slot {m n : ℕ} (f : Fin m → Fin n → X)
    (i : Fin m) (j : Fin n) :
    ((List.ofFn fun a => List.ofFn (f a)).flatten)[i.val*n+j.val]? = some (f i j) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, zero_mul, zero_add, List.ofFn_succ, List.flatten_cons]
      rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
      simp
    · simp only [Fin.val_succ, List.ofFn_succ, List.flatten_cons]
      rw [List.getElem?_append_right (by simp only [List.length_ofFn, Nat.add_mul, Nat.one_mul]; omega)]
      simp only [List.length_ofFn]
      have he : (i.val+1)*n+j.val-n = i.val*n+j.val := by simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [he]
      exact ih (fun a => f a.succ) i

end SqrtDiffusion.Algorithm.Execution
