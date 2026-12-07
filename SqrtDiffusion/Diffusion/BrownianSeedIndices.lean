import SqrtDiffusion.Diffusion.BrownianSeed
import Mathlib.Order.Interval.Finset.Nat

/-! # Exact original Gaussian addresses, with no level or root reuse -/
namespace SqrtDiffusion.Diffusion.Brownian

theorem seedIndex_pos (n : ℕ) (j : Fin (2^n)) : 0 < 2^n+j.val := by
  have : 0 < (2:ℕ)^n := by positivity
  omega

theorem seedIndex_lt_next (n : ℕ) (j : Fin (2^n)) : 2^n+j.val < 2^(n+1) := by
  rw [pow_succ]
  omega

theorem seedIndex_lt_of_lt {n m : ℕ} (hnm : n < m) (j : Fin (2^n)) :
    2^n+j.val < 2^m :=
  (seedIndex_lt_next n j).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem seedIndex_different_levels {n m : ℕ} (hnm : n < m)
    (j : Fin (2^n)) (k : Fin (2^m)) : 2^n+j.val ≠ 2^m+k.val := by
  have := seedIndex_lt_of_lt hnm j
  omega

theorem level_indices_image (n : ℕ) :
    (Finset.range (2^n)).image (fun j => 2^n+j) = Finset.Ico (2^n) (2^(n+1)) := by
  ext k
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Ico,pow_succ]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro hk
    exact ⟨k-2^n,by omega,by omega⟩

theorem levels_below_union (m : ℕ) :
    (Finset.range m).biUnion (fun n => Finset.Ico (2^n) (2^(n+1))) = Finset.Ico 1 (2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one,Finset.biUnion_insert,ih,Finset.union_comm]
    exact Finset.Ico_union_Ico_eq_Ico (Nat.one_le_pow m 2 (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem root_and_levels_prefix (m : ℕ) :
    insert 0 ((Finset.range m).biUnion
      (fun n => (Finset.range (2^n)).image (fun j => 2^n+j))) = Finset.range (2^m) := by
  simp_rw [level_indices_image]
  rw [levels_below_union]
  ext k
  simp only [Finset.mem_insert,Finset.mem_Ico,Finset.mem_range]
  have : 0 < (2:ℕ)^m := by positivity
  omega

end SqrtDiffusion.Diffusion.Brownian
