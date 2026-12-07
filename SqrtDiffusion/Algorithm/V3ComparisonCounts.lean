import SqrtDiffusion.Algorithm.V3Grid
import SqrtDiffusion.Parameters.DirApproxSchedData
import SqrtDiffusion.Parameters.DirApproxSchedScales
import SqrtDiffusion.Parameters.DirApproxSchedPrecision
import SqrtDiffusion.Parameters.ReservationLogBounds
import SqrtDiffusion.Algorithm.V3ComparisonFirstException

/-! # The counts of the potential intervals against the schedule (`cor:first-exception`, arithmetic)

`top_down_proof.tex`, proof of `cor:first-exception`: *there are at most `L_u/h` coarse intervals of length `h`, and the
coarse lengths form `O(𝔏₁)` dyadic depths ... there are at most `C(1 + L_u/h_f)` boundary intervals*.

For a `V3Grid` with the step sizes `h_c`, `h_f` of the schedule `S : DirApproxSchedData`:

* `hC_div_hF_le`: `h_c/h_f ≤ 𝔡₂`;
* `fineDepth_le`: the number `D` of dyadic depths is at most `(2 C_{𝔏₂} + 5) 𝔏₁`
  (`2^{D-1} < h_c/h_f ≤ 𝔡₂` and `log 𝔡₂ ≤ (C_{𝔏₂} + 2) 𝔏₁`, `Common.reservation_log_d2_le`);
* `boundaryCount_le`: `N_b ≤ 4 𝔡₂ + L_u 𝔏₂⁴ 𝔡₂ + 1`.
-/

noncomputable section
open Finset

namespace SqrtDiffusion.Algorithm.V3Comparison

open SqrtDiffusion.Parameters SqrtDiffusion.Algorithm

variable (S : DirApproxSchedData) (G : V3Grid) (hGc : G.hC = S.hC) (hGf : G.hF = S.hF)

theorem hC_div_hF_le : S.hC / S.hF ≤ S.d2 := by
  have hn := S.sched.retainedCal_one_le_n0_add_L1
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have hd := S.d2_pos
  have hC : S.hC = 1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7) := rfl
  have hF : S.hF = 1 / (S.L2 ^ 4 * S.d2) := rfl
  rw [hC, hF, div_div_div_eq, div_le_iff₀ (by positivity)]
  have h3 : 1 ≤ S.L2 ^ 3 := one_le_pow₀ hL2
  have h4 : S.L2 ^ 4 * S.d2 * 1 ≤ S.d2 * ((S.sched.n0 + S.L1) * S.L2 ^ 7) := by
    have h7 : S.L2 ^ 4 ≤ S.L2 ^ 7 := pow_le_pow_right₀ hL2 (by norm_num)
    nlinarith [mul_le_mul h7 hn zero_le_one (by positivity)]
  linarith

include hGc hGf in
/-- The number of dyadic depths `D` is at most `(2 C_{𝔏₂} + 5) 𝔏₁`. -/
theorem fineDepth_le : (G.fineDepth : ℝ) ≤ (2 * (S.c.CL2 : ℝ) + 5) * S.L1 := by
  by_cases h0 : G.fineDepth = 0
  · rw [h0]
    have := S.L1_pos
    have : (0 : ℝ) ≤ 2 * (S.c.CL2 : ℝ) + 5 := by positivity
    simp only [Nat.cast_zero]
    positivity
  · have hD : 1 ≤ G.fineDepth := Nat.one_le_iff_ne_zero.2 h0
    have h1 := (G.lt_fineDepth_iff (G.fineDepth - 1)).1 (by omega)
    have hm := G.pow_mul_mesh (G.fineDepth - 1)
    have hFp := G.hF_pos
    have h2 : (2 : ℝ) ^ (G.fineDepth - 1) < G.hC / G.hF := by
      rw [lt_div_iff₀ hFp]
      have := G.mesh_pos (G.fineDepth - 1)
      have h3 : G.hF * 2 ^ (G.fineDepth - 1) < G.mesh (G.fineDepth - 1) * 2 ^ (G.fineDepth - 1) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      linarith
    have h4 : G.hC / G.hF ≤ S.d2 := by
      rw [hGc, hGf]
      exact hC_div_hF_le S
    have h5 : ((G.fineDepth - 1 : ℕ) : ℝ) * Real.log 2 < Real.log S.d2 := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) (h2.trans_le h4)
    have h6 := Common.reservation_log_d2_le S.sched.common
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hL1 := S.L1_pos
    have hL1' := S.one_lt_L1
    have h7 : ((G.fineDepth - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((S.c.CL2 : ℝ) + 2) * S.L1 := by
      have : ((G.fineDepth - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((G.fineDepth - 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
      have h8 : Real.log S.d2 ≤ ((S.c.CL2 : ℝ) + 2) * S.L1 := h6
      linarith
    have h9 : ((G.fineDepth - 1 : ℕ) : ℝ) = (G.fineDepth : ℝ) - 1 := by
      rw [Nat.cast_sub hD]; simp
    rw [h9] at h7
    nlinarith

include hGc hGf in
/-- The number of boundary intervals: `N_b ≤ 4 𝔡₂ + L_u 𝔏₂⁴ 𝔡₂ + 1`. -/
theorem boundaryCount_le :
    (G.boundaryCount : ℝ) ≤ 4 * S.d2 + G.span * S.L2 ^ 4 * S.d2 + 1 := by
  have hd := S.d2_pos
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have hF : 1 / G.hF = S.L2 ^ 4 * S.d2 := by
    rw [hGf]; show 1 / (1 / (S.L2 ^ 4 * S.d2)) = _; rw [one_div_one_div]
  have hspan := G.span_pos
  by_cases h : G.hF < G.hC
  · have h1 := G.boundaryCount_lt_of_lt h
    have h2 : 4 * G.hC / G.hF ≤ 4 * S.d2 := by
      have := hC_div_hF_le S
      rw [hGc, hGf]
      rw [mul_div_assoc]
      linarith
    have : 0 ≤ G.span * S.L2 ^ 4 * S.d2 := by positivity
    linarith
  · have h1 := G.boundaryCount_lt_of_not h
    have h2 : G.span / G.hF = G.span * (S.L2 ^ 4 * S.d2) := by
      rw [div_eq_mul_one_div, hF]
    have : 0 ≤ 4 * S.d2 := by positivity
    nlinarith

end SqrtDiffusion.Algorithm.V3Comparison
