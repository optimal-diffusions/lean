import SqrtDiffusion.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# The computed-cache guards from the direct coarse parameter scale (T5 item 3, part 10)

The tilt guard `hc` (constant `34 h²`, exponent `(4*ϑ/15)`, computed budget `B̂ = B + E_c²/240`) and the scalar
guard `heps` of the computed-cache hull bounds follow from the constants-only structure
`CoarseTrajectoryScale ϑ J b d1 h L Cstar` (`b = 𝔏₂` large, `h L = b^{-4}`, `h² d1 ≤ b^{-5}`, ...; the tested
covariance scale is `12 L`) together with the cache margin `h² E_c² ≤ b^{-3}` (that is,
`h E_c ≤ b^{-3/2}`, the manuscript's margin `h E_h ≪ 1` of Appendix `app:parameters`) and the displacement
bound `δ ≤ coarseTrajectoryDelta` of the computed auxiliary points.  This is the computed-cache counterpart
of `CoarseTrajectoryScale.tilt_guard` / `epsilon_sq_guard` (exponent `(2*ϑ/5)`, no cache error); the existing
calibration constant `10^8 J³ ≤ b` suffices, no new calibration constant is needed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open scoped BigOperators

namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale

open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior

/-- `log (6.4 · 10⁷) ≤ 20` (since `e²⁰ > 4.8 · 10⁸`). -/
theorem log_sixtyfour_million_le : Real.log (64000000 : ℝ) ≤ 20 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.7 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
  have h4 : (64000000 : ℝ) ≤ 2.7 ^ 20 := by norm_num
  linarith

variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
include p

/-- The exponent range gives `ϑ ≥ 10⁻⁶` and `ϑ ≤ 1/32`. -/
theorem computed_theta_lo : (1 : ℝ) / 1000000 ≤ ϑ := p.theta_lo

theorem computed_theta_hi : ϑ ≤ 1 / 32 := p.theta_hi

/-- The computed budget times `h²` is at most `2 b^{-3}`. -/
theorem computed_h2budget_le {δ Ec : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec ≤ 2 / b ^ 3 := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.Dbar_le
  have hϑ0 := p.theta_pos
  have hϑ1 := p.computed_theta_hi
  have hδsq : δ ^ 2 ≤ coarseTrajectoryDelta J b h L Cstar ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  have h1 : retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec ≤
      coarseTrajectoryDbar J b d1 h L Cstar + Ec ^ 2 / 240 := by
    have hc : (4 * ϑ / 15) * (1 / 2 * Ec ^ 2) ≤ Ec ^ 2 / 240 := by
      nlinarith [mul_le_mul_of_nonneg_right hϑ1 (sq_nonneg Ec)]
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
  calc h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec
      ≤ h ^ 2 * (coarseTrajectoryDbar J b d1 h L Cstar + Ec ^ 2 / 240) := h2
    _ = h ^ 2 * coarseTrajectoryDbar J b d1 h L Cstar + (h ^ 2 * Ec ^ 2) / 240 := by ring
    _ ≤ 1 / b ^ 3 + (1 / b ^ 3) / 240 := add_le_add (hdb.trans h3) (by gcongr)
    _ ≤ 2 / b ^ 3 := by
      have : (1 / b ^ 3) / 240 ≤ 1 / b ^ 3 := by
        have : 0 ≤ 1 / b ^ 3 := by positivity
        linarith
      calc 1 / b ^ 3 + (1 / b ^ 3) / 240 ≤ 1 / b ^ 3 + 1 / b ^ 3 := by linarith
        _ = 2 / b ^ 3 := by ring

theorem computed_log_guard_le : Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L))) ≤ 1921 * b := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hϑ := p.computed_theta_lo
  have hmin : 1 / b ^ 2 ≤ min 1 (12 * L) := by
    apply le_min
    · exact (div_le_one (pow_pos hb 2)).mpr (one_le_pow₀ p.large.le)
    · exact p.tolerance_lower.trans (by linarith)
  have hm : 0 < min 1 (12 * L) := lt_min (by norm_num) (by positivity)
  have hθ : 1 / 4000000 ≤ 4 * ϑ / 15 := by linarith
  have harg : 16 / (((4*ϑ/15)) * min 1 (12 * L)) ≤ 64000000 * b ^ 2 := by
    have hθpos : (0 : ℝ) < 4 * ϑ / 15 := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ b ^ 2 * min 1 (12 * L) := by
      have := mul_le_mul_of_nonneg_left hmin (sq_nonneg b)
      have e : b ^ 2 * (1 / b ^ 2) = 1 := by field_simp
      linarith
    have h2 : 16 ≤ 64000000 * b ^ 2 * ((4 * ϑ / 15) * min 1 (12 * L)) := by
      have h3 : (1 : ℝ) / 4000000 * (b ^ 2 * min 1 (12 * L)) ≤ (4 * ϑ / 15) * (b ^ 2 * min 1 (12 * L)) :=
        mul_le_mul_of_nonneg_right hθ (by positivity)
      nlinarith
    exact h2
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 16 / (((4*ϑ/15)) * min 1 (12 * L))) harg
  rw [Real.log_mul (by norm_num : (64000000 : ℝ) ≠ 0) (pow_ne_zero 2 hb.ne'), Real.log_pow] at hl
  have h64 := log_sixtyfour_million_le
  have hlogb := Real.log_le_sub_one_of_pos hb
  have hb1 := p.large.le
  push_cast at hl
  nlinarith

/-- **Computed tilt guard** for the direct coarse parameter scale: the `hc` hypothesis of the computed-cache
hull bounds (`directComputed_point_tilt_small`, `directComputedField_norm_le`, ...) with
`(L, D, Q, δ) = (12 L, 16 d1, coarseTrajectoryQ J b, δ)`. -/
theorem computed_tilt_guard {δ Ec : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L)))) ≤ (4*ϑ/15) := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.computed_h2budget_le hδ0 hδ hEc
  have hlog := p.computed_log_guard_le
  have hh2 := p.step_square_plain
  have hϑ := p.computed_theta_lo
  have hl0 : 0 ≤ Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L))) := by
    have hL := p.tolerance_pos
    have hmin1 : min 1 (12 * L) ≤ 1 := min_le_left _ _
    have hm : 0 < min 1 (12 * L) := lt_min (by norm_num) (by positivity)
    have hθpos : (0 : ℝ) < 4 * ϑ / 15 := by linarith
    have hθ1 : 4 * ϑ / 15 ≤ 1 := by have := p.computed_theta_hi; linarith
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hhl : h ^ 2 * Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L))) ≤ 1921 / b ^ 4 := by
    calc h ^ 2 * Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L))) ≤ (1 / b ^ 5) * (1921 * b) :=
          mul_le_mul hh2 hlog hl0 (by positivity)
      _ = 1921 / b ^ 4 := by field_simp
  have hb3 : (1000000000000000000000000 : ℝ) ≤ b ^ 3 := by
    have : (100000000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hbig 3
    linarith [this]
  have hb4 : 1 / b ^ 4 ≤ 1 / b ^ 3 := one_div_le_one_div_of_le (pow_pos hb 3)
    (pow_le_pow_right₀ p.large.le (by norm_num))
  have hz : 1 / b ^ 3 ≤ 1 / 1000000000000000000000000 :=
    one_div_le_one_div_of_le (by norm_num) hb3
  have e : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L)))) =
      2176 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) +
      2176 * (h ^ 2 * Real.log (16 / (((4*ϑ/15)) * min 1 (12 * L)))) := by ring
  rw [e]
  have h2b : 2 / b ^ 3 = 2 * (1 / b ^ 3) := by ring
  have h1921 : 1921 / b ^ 4 = 1921 * (1 / b ^ 4) := by ring
  rw [h2b] at hD
  rw [h1921] at hhl
  have : 2176 * (2 * (1 / b ^ 3)) + 2176 * (1921 * (1 / b ^ 3)) ≤ (4*ϑ/15) := by
    have : 2176 * (2 * (1 / b ^ 3)) + 2176 * (1921 * (1 / b ^ 3)) = 4184448 * (1 / b ^ 3) := by ring
    rw [this]
    calc 4184448 * (1 / b ^ 3) ≤ 4184448 * (1 / 1000000000000000000000000) := by gcongr
      _ ≤ 1 / 4000000 := by norm_num
      _ ≤ (4*ϑ/15) := by linarith
  nlinarith

/-- **Computed scalar guard**: the `heps` hypothesis of the computed-cache hull bounds. -/
theorem computed_epsilon_sq_guard {δ Ec : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) :
    3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
        ((4*ϑ/15))) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hbig := p.computed_big
  have hD := p.computed_h2budget_le hδ0 hδ hEc
  have hϑ := p.computed_theta_lo
  have hB0 : 0 ≤ h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec := by
    have h1 : 0 ≤ retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec := by
      unfold retainedTrajCCBudget positiveTrajectoryBudget
      have := p.Q_pos; have := p.tolerance_pos; have := p.intrinsic
      have : 0 ≤ ϑ := by linarith
      positivity
    positivity
  have hsq : (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) ^ 2 ≤
      (2 / b ^ 3) ^ 2 := pow_le_pow_left₀ hB0 hD 2
  have hC := one_le_interpolationRemainderConstant_two
  have hQ : 128 / b ≤ coarseTrajectoryQ J b := by
    unfold coarseTrajectoryQ
    have := p.J_cube
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hb5 : (100000000 : ℝ) ≤ b ^ 5 := by
    have : b ≤ b ^ 5 := le_self_pow₀ p.large.le (by norm_num)
    linarith
  have hθ : 1 / 4000000 ≤ 4 * ϑ / 15 := by linarith
  have hθpos : (0 : ℝ) < 4 * ϑ / 15 := by linarith
  -- `34 h² B̂ / θ' ≤ 34 · 4 · 10⁶ · (h² B̂)`
  have hdiv : 34 * h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
      ((4*ϑ/15)) ≤ 136000000 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) := by
    rw [div_le_iff₀ hθpos]
    have h1 : 136000000 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) *
        (4 * ϑ / 15) ≥ 136000000 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) *
        (1 / 4000000) := mul_le_mul_of_nonneg_left hθ (by positivity)
    nlinarith
  have hnn : 0 ≤ 34 * h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
      ((4*ϑ/15)) := by
    have : 0 ≤ h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec := hB0
    have e : 34 * h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec =
        34 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) := by ring
    rw [e]; positivity
  have hsq2 := pow_le_pow_left₀ hnn hdiv 2
  have h2 : 3584 * (136000000 * (2 / b ^ 3)) ^ 2 ≤ 4096 / b := by
    have : 3584 * (136000000 * (2 / b ^ 3)) ^ 2 = 265158656000000000000 / b ^ 6 := by
      rw [mul_pow, div_pow]; ring
    rw [this, div_le_div_iff₀ (pow_pos hb 6) hb]
    have : b ^ 6 = b * b ^ 5 := by ring
    rw [this]
    have hb5' : (100000000 : ℝ) ^ 4 ≤ b ^ 5 := by
      have : (100000000 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
      have h5 : b ^ 4 ≤ b ^ 5 := pow_le_pow_right₀ p.large.le (by norm_num)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hb5' hb.le, pow_pos hb 5]
  have hprod : (136000000 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec)) ^ 2 ≤
      (136000000 * (2 / b ^ 3)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 136000000)
    exact pow_le_pow_left₀ (by positivity) this 2
  calc 3584 * (34 * h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec /
        ((4*ϑ/15))) ^ 2
      ≤ 3584 * (136000000 * (h ^ 2 * retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec)) ^ 2 := by
        gcongr
    _ ≤ 3584 * (136000000 * (2 / b ^ 3)) ^ 2 := by gcongr
    _ ≤ 4096 / b := h2
    _ = 32 * (128 / b) := by ring
    _ ≤ 32 * coarseTrajectoryQ J b := by gcongr
    _ ≤ 32 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b := by
      have := p.Q_pos
      nlinarith

end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
