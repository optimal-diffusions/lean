import SqrtDiffusion.Parameters.CoarseTrajectoryCalibration
import SqrtDiffusion.Algorithm.Execution.FineEulerCalibration

/-! # Exact schedule supplies the scalar induction inputs, including the fine-boundary width -/
noncomputable section
namespace SqrtDiffusion.Parameters

/-- Only source scalar identities and constants occur here; no analytic certificate is a field. -/
structure CoarseTrajectoryScale (J : ℕ) (b d1 h L Cstar : ℝ) : Prop where
  nodes : 2 ≤ J
  large : 1 < b
  intrinsic : 1 ≤ d1
  step_pos : 0 < h
  tolerance_pos : 0 < L
  auxiliary_nonneg : 0 ≤ Cstar
  product : h*L = 1/b^4
  step_square : h^2*d1 ≤ 1/b^5
  tolerance_upper : L ≤ b*d1
  tolerance_lower : 1/b^2 ≤ L
  budget : coarseTrajectoryB Cstar*(J:ℝ)^3 ≤ b

namespace ExactSchedule
variable {c : Constants} {data : ProblemData}

theorem coarseTrajectory_tolerance_upper (p : ExactSchedule c data) {h : ℝ} (hlo : p.hF ≤ h) :
    p.tolerance h ≤ p.common.L2*p.common.d1 := by
  have hh := p.hF_pos.trans_le hlo
  have he := p.step_mul_tolerance_eq hh hlo
  have hi := SqrtDiffusion.Algorithm.Execution.fineEuler_hF_identity p
  have hbase : p.hF*(p.common.L2*p.common.d1) = 1/p.common.L2^4 := by
    calc _ = p.common.L2*(p.hF*p.common.d1) := by ring
         _ = _ := by rw [hi]; field_simp
  apply (mul_le_mul_iff_right₀ p.hF_pos).mp
  calc p.hF*p.tolerance h ≤ h*p.tolerance h :=
      mul_le_mul_of_nonneg_right hlo (p.tolerance_pos h).le
    _ = p.hF*(p.common.L2*p.common.d1) := he.trans hbase.symm

theorem coarseTrajectory_tolerance_lower (p : ExactSchedule c data) {h : ℝ}
    (hlo : p.hF ≤ h) (hhi : h ≤ p.hC) : 1/p.common.L2^2 ≤ p.tolerance h := by
  have hh := p.hF_pos.trans_le hlo
  have hb := hhi.trans p.prefix_hC_le
  have hp := pow_pos p.common.L2_pos 2
  have hmul : p.common.L2^2*h ≤ 1 := by
    have := (le_div_iff₀ hp).mp hb
    nlinarith
  have hden : p.common.L2^4*h ≤ p.common.L2^2 := by
    calc _ = p.common.L2^2*(p.common.L2^2*h) := by ring
         _ ≤ p.common.L2^2*1 := mul_le_mul_of_nonneg_left hmul hp.le
         _ = _ := mul_one _
  simp only [tolerance, localTolerance, max_eq_left hlo]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos p.common.L2_pos 4) hh) hden

theorem coarseTrajectory_scale (p : ExactSchedule c data) {Cstar : ℝ} (hC : 0 ≤ Cstar)
    (hc : CoarseTrajectoryCalibration c Cstar) {h : ℝ} (hlo : p.hF ≤ h) (hhi : h ≤ p.hC) :
    CoarseTrajectoryScale p.common.J p.common.L2 p.common.d1 h (p.tolerance h) Cstar := by
  have hh := p.hF_pos.trans_le hlo
  refine ⟨?_, p.common.one_lt_L2, p.common.one_lt_d1.le, hh, p.tolerance_pos h, hC,
    p.step_mul_tolerance_eq hh hlo, ?_, p.coarseTrajectory_tolerance_upper hlo,
    p.coarseTrajectory_tolerance_lower hlo hhi, p.common.coarseTrajectory_B_mul_J_cube_le hC hc⟩
  · have hj := p.common.J_bounds.1
    have hC0 := c.one_le_C0
    have hL1 := p.common.one_lt_L1
    have hr : 1 < (p.common.J:ℝ) := by
      change c.C0*p.common.L1 ≤ _ at hj
      nlinarith
    have hn : 1 < p.common.J := by exact_mod_cast hr
    omega
  · rw [← SqrtDiffusion.Algorithm.Execution.eulerNominal_hC_identity p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhi 2) p.common.d1_pos.le
end ExactSchedule
end SqrtDiffusion.Parameters
