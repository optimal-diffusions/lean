import SqrtDiffusion.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.Posterior.DirectComputedCacheControl

/-!
# The computed-cache guards from the direct coarse parameter scale (T5 item 3, part 10)

The tilt guard `hc` (constant `34 h²`, exponent `1/120`, computed budget `B̂ = B + E_c²/240`) and the scalar
guard `heps` of the computed-cache hull bounds follow from the constants-only structure
`CoarseTrajectoryScale J b d1 h L Cstar` (`b = 𝔏₂` large, `h L = b^{-4}`, `h² d1 ≤ b^{-5}`, ...; the tested
covariance scale is `12 L`) together with the cache margin `h² E_c² ≤ b^{-3}` (that is,
`h E_c ≤ b^{-3/2}`, the manuscript's margin `h E_h ≪ 1` of Appendix `app:parameters`) and the displacement
bound `δ ≤ coarseTrajectoryDelta` of the computed auxiliary points.  This is the computed-cache counterpart
of `CoarseTrajectoryScale.tilt_guard` / `epsilon_sq_guard` (exponent `1/80`, no cache error); the existing
calibration constant `10^8 J³ ≤ b` suffices, no new calibration constant is needed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators

namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale

open SqrtDiffusion.Posterior

variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem computed_big : (100000000 : ℝ) ≤ b := by
  have h1 := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have h2 := p.J_cube
  nlinarith

/-- The computed budget times `h²` is at most `2 b^{-3}`. -/
theorem computed_h2budget_le {δ Ec : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec ≤ 2 / b ^ 3 := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.Dbar_le
  have hδsq : δ ^ 2 ≤ coarseTrajectoryDelta J b h L Cstar ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  have h1 : retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec ≤
      coarseTrajectoryDbar J b d1 h L Cstar + Ec ^ 2 / 240 := by
    unfold retainedTrajCCBudget positiveTrajectoryBudget coarseTrajectoryDbar positiveTrajectoryBudget
    linarith
  have hdb : h ^ 2 * coarseTrajectoryDbar J b d1 h L Cstar ≤ 400 / b ^ 4 := by
    calc h ^ 2 * coarseTrajectoryDbar J b d1 h L Cstar ≤ h ^ 2 * (400 * (J : ℝ) ^ 3 * d1) :=
          mul_le_mul_of_nonneg_left hD (sq_nonneg h)
      _ = (400 * (J : ℝ) ^ 3) * (h ^ 2 * d1) := by ring
      _ ≤ (400 * (J : ℝ) ^ 3) * (1 / b ^ 5) :=
          mul_le_mul_of_nonneg_left p.step_square (by positivity)
      _ ≤ (400 * b) * (1 / b ^ 5) :=
          mul_le_mul_of_nonneg_right (by nlinarith [p.J_cube_le_b]) (by positivity)
      _ = 400 / b ^ 4 := by field_simp
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
  have h3 : 400 / b ^ 4 ≤ 1 / b ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hb 4) (pow_pos hb 3)]
    nlinarith [pow_pos hb 3]
  calc h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec
      ≤ h ^ 2 * (coarseTrajectoryDbar J b d1 h L Cstar + Ec ^ 2 / 240) := h2
    _ = h ^ 2 * coarseTrajectoryDbar J b d1 h L Cstar + (h ^ 2 * Ec ^ 2) / 240 := by ring
    _ ≤ 1 / b ^ 3 + (1 / b ^ 3) / 240 := add_le_add (hdb.trans h3) (by gcongr)
    _ ≤ 2 / b ^ 3 := by
      have : (1 / b ^ 3) / 240 ≤ 1 / b ^ 3 := by
        have : 0 ≤ 1 / b ^ 3 := by positivity
        linarith
      calc 1 / b ^ 3 + (1 / b ^ 3) / 240 ≤ 1 / b ^ 3 + 1 / b ^ 3 := by linarith
        _ = 2 / b ^ 3 := by ring

theorem computed_log_guard_le : Real.log (16 / ((1 / 120) * min 1 (12 * L))) ≤ 1921 * b := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hmin : 1 / b ^ 2 ≤ min 1 (12 * L) := by
    apply le_min
    · exact (div_le_one (pow_pos hb 2)).mpr (one_le_pow₀ p.large.le)
    · exact p.tolerance_lower.trans (by linarith)
  have hm : 0 < min 1 (12 * L) := lt_min (by norm_num) (by positivity)
  have harg : 16 / ((1 / 120) * min 1 (12 * L)) ≤ 1920 * b ^ 2 := by
    calc _ = 1920 / min 1 (12 * L) := by ring
         _ ≤ 1920 / (1 / b ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hmin
         _ = _ := by field_simp
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 16 / ((1 / 120) * min 1 (12 * L))) harg
  rw [Real.log_mul (by norm_num : (1920 : ℝ) ≠ 0) (pow_ne_zero 2 hb.ne'), Real.log_pow] at hl
  have h1920 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1920)
  have hlogb := Real.log_le_sub_one_of_pos hb
  have hb1 := p.large.le
  push_cast at hl
  nlinarith

/-- **Computed tilt guard** for the direct coarse parameter scale: the `hc` hypothesis of the computed-cache
hull bounds (`directComputed_point_tilt_small`, `directComputedField_norm_le`, ...) with
`(L, D, Q, δ) = (12 L, 16 d1, coarseTrajectoryQ J b, δ)`. -/
theorem computed_tilt_guard {δ Ec : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    64 * (34 * h ^ 2) * (retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec +
      Real.log (16 / ((1 / 120) * min 1 (12 * L)))) ≤ 1 / 120 := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.computed_h2budget_le hδ0 hδ hEc
  have hlog := p.computed_log_guard_le
  have hh2 := p.step_square_plain
  have hl0 : 0 ≤ Real.log (16 / ((1 / 120) * min 1 (12 * L))) := by
    have hL := p.tolerance_pos
    have hmin1 : min 1 (12 * L) ≤ 1 := min_le_left _ _
    have hm : 0 < min 1 (12 * L) := lt_min (by norm_num) (by positivity)
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hhl : h ^ 2 * Real.log (16 / ((1 / 120) * min 1 (12 * L))) ≤ 1921 / b ^ 4 := by
    calc h ^ 2 * Real.log (16 / ((1 / 120) * min 1 (12 * L))) ≤ (1 / b ^ 5) * (1921 * b) :=
          mul_le_mul hh2 hlog hl0 (by positivity)
      _ = 1921 / b ^ 4 := by field_simp
  have hb3 : (1000000000000000000000000 : ℝ) ≤ b ^ 3 := by
    have : (100000000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hbig 3
    linarith [this]
  have hb4 : 1 / b ^ 4 ≤ 1 / b ^ 3 := one_div_le_one_div_of_le (pow_pos hb 3)
    (pow_le_pow_right₀ p.large.le (by norm_num))
  have hz : 1 / b ^ 3 ≤ 1 / 1000000000000000000000000 :=
    one_div_le_one_div_of_le (by norm_num) hb3
  have e : 64 * (34 * h ^ 2) * (retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec +
      Real.log (16 / ((1 / 120) * min 1 (12 * L)))) =
      2176 * (h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) +
      2176 * (h ^ 2 * Real.log (16 / ((1 / 120) * min 1 (12 * L)))) := by ring
  rw [e]
  have h2b : 2 / b ^ 3 = 2 * (1 / b ^ 3) := by ring
  have h1921 : 1921 / b ^ 4 = 1921 * (1 / b ^ 4) := by ring
  rw [h2b] at hD
  rw [h1921] at hhl
  have : 2176 * (2 * (1 / b ^ 3)) + 2176 * (1921 * (1 / b ^ 3)) ≤ 1 / 120 := by
    have : 2176 * (2 * (1 / b ^ 3)) + 2176 * (1921 * (1 / b ^ 3)) = 4184448 * (1 / b ^ 3) := by ring
    rw [this]
    calc 4184448 * (1 / b ^ 3) ≤ 4184448 * (1 / 1000000000000000000000000) := by gcongr
      _ ≤ 1 / 120 := by norm_num
  nlinarith

/-- **Computed scalar guard**: the `heps` hypothesis of the computed-cache hull bounds. -/
theorem computed_epsilon_sq_guard {δ Ec : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    3584 * (34 * h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
        (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.computed_h2budget_le hδ0 hδ hEc
  have hB0 : 0 ≤ h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec := by
    have h1 : 0 ≤ retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec := by
      unfold retainedTrajCCBudget positiveTrajectoryBudget
      have := p.Q_pos; have := p.tolerance_pos; have := p.intrinsic
      positivity
    positivity
  have hsq : (h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) ^ 2 ≤
      (2 / b ^ 3) ^ 2 := pow_le_pow_left₀ hB0 hD 2
  have hC := one_le_interpolationRemainderConstant_two
  have hQ : 128 / b ≤ coarseTrajectoryQ J b := by
    unfold coarseTrajectoryQ
    have := p.J_cube
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hb5 : (100000000 : ℝ) ≤ b ^ 5 := by
    have : b ≤ b ^ 5 := le_self_pow₀ p.large.le (by norm_num)
    linarith
  have h1 : 3584 * (34 * h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
        (1 / 120)) ^ 2 =
      59660697600 * (h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) ^ 2 := by
    ring
  rw [h1]
  have h2 : 59660697600 * (2 / b ^ 3) ^ 2 ≤ 4096 / b := by
    have : 59660697600 * (2 / b ^ 3) ^ 2 = 238642790400 / b ^ 6 := by
      rw [div_pow]; ring
    rw [this, div_le_div_iff₀ (pow_pos hb 6) hb]
    have : b ^ 6 = b * b ^ 5 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hb5 hb.le]
  calc 59660697600 * (h ^ 2 * retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) ^ 2
      ≤ 59660697600 * (2 / b ^ 3) ^ 2 := by gcongr
    _ ≤ 4096 / b := h2
    _ = 32 * (128 / b) := by ring
    _ ≤ 32 * coarseTrajectoryQ J b := by gcongr
    _ ≤ 32 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b := by
      have := p.Q_pos
      nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
