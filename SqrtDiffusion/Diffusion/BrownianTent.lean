import SqrtDiffusion.Diffusion.ForcingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deterministic dyadic tents for the actual Brownian series

The ordinal is retained even at endpoints where several tent values are zero.
The tents have disjoint open supports; no probability law is assumed here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open Set

 def tent (j : ℕ) (x : ℝ) : ℝ := max 0 (1 - |2*x-(2*(j:ℝ)+1)|)

 theorem tent_nonneg (j : ℕ) (x : ℝ) : 0 ≤ tent j x := le_max_left _ _

 theorem tent_le_one (j : ℕ) (x : ℝ) : tent j x ≤ 1 := by
  unfold tent
  exact max_le (by norm_num) (by have := abs_nonneg (2*x-(2*(j:ℝ)+1)); linarith)

 theorem tent_pos_iff (j : ℕ) (x : ℝ) :
    0 < tent j x ↔ (j:ℝ) < x ∧ x < (j:ℝ)+1 := by
  simp only [tent, lt_max_iff, lt_self_iff_false, false_or, sub_pos, abs_lt]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

 theorem tent_nonzero_unique {j k : ℕ} {x : ℝ}
    (hj : tent j x ≠ 0) (hk : tent k x ≠ 0) : j = k := by
  have hjp := (tent_pos_iff j x).mp (lt_of_le_of_ne (tent_nonneg j x) (Ne.symm hj))
  have hkp := (tent_pos_iff k x).mp (lt_of_le_of_ne (tent_nonneg k x) (Ne.symm hk))
  by_contra h
  obtain hlt | hlt := lt_or_gt_of_ne h
  · have hd : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.add_one_le_iff.mpr hlt
    linarith [hjp.2,hkp.1]
  · have hd : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.add_one_le_iff.mpr hlt
    linarith [hkp.2,hjp.1]

 theorem tent_natCast (j r : ℕ) : tent j (r:ℝ) = 0 := by
  by_contra h
  obtain ⟨h1,h2⟩ := (tent_pos_iff j (r:ℝ)).mp
    (lt_of_le_of_ne (tent_nonneg j (r:ℝ)) (Ne.symm h))
  have h1' : j < r := by exact_mod_cast h1
  have h2' : r < j+1 := by exact_mod_cast h2
  omega

 theorem tent_midpoint (j : ℕ) : tent j ((j:ℝ)+1/2) = 1 := by
  unfold tent
  have h : 2*((j:ℝ)+1/2)-(2*(j:ℝ)+1) = 0 := by ring
  rw [h]
  norm_num

 theorem tent_other_midpoint {j k : ℕ} (hjk : j ≠ k) :
    tent j ((k:ℝ)+1/2) = 0 := by
  by_contra h
  exact hjk (tent_nonzero_unique h (by rw [tent_midpoint]; norm_num))

 theorem continuous_tent (j : ℕ) : Continuous (tent j) := by
  unfold tent
  fun_prop

 def levelTent (n j : ℕ) (t : ℝ) : ℝ := tent j ((2:ℝ)^n*t)

 theorem continuous_levelTent (n j : ℕ) : Continuous (levelTent n j) :=
  (continuous_tent j).comp (continuous_const.mul continuous_id)

 theorem levelTent_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ levelTent n j t :=
  tent_nonneg _ _

 theorem levelTent_le_one (n j : ℕ) (t : ℝ) : levelTent n j t ≤ 1 :=
  tent_le_one _ _

 theorem levelTent_zero (n j : ℕ) : levelTent n j 0 = 0 := by
  simpa only [levelTent,mul_zero,Nat.cast_zero] using tent_natCast j 0

 theorem levelTent_one (n j : ℕ) : levelTent n j 1 = 0 := by
  simpa only [levelTent,mul_one,Nat.cast_pow,Nat.cast_ofNat] using tent_natCast j (2^n)

 theorem levelTent_nonzero_unique {n j k : ℕ} {t : ℝ}
    (hj : levelTent n j t ≠ 0) (hk : levelTent n k t ≠ 0) : j = k :=
  tent_nonzero_unique hj hk

 theorem levelTent_source (n j : ℕ) (t : ℝ) :
    levelTent n j t = max 0 (1 - |(2:ℝ)^(n+1)*t-(2*(j:ℝ)+1)|) := by
  simp only [levelTent,tent,pow_succ]
  congr 3
  ring

end SqrtDiffusion.Diffusion.Brownian
