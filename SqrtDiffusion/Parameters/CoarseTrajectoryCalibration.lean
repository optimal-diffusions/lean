import SqrtDiffusion.Algorithm.Execution.DispatchCalibration
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget

/-! # Constants-before-data calibration for the actual coarse trajectory induction -/
noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Posterior

/-- The one fixed sampled-coefficient displacement constant. -/
def coarseTrajectoryA : ℝ := 6912 * Real.sqrt (6 * interpolationRemainderConstant 2)

/-- A single generous tilt-budget constant. -/
def coarseTrajectoryE : ℝ := 1100000

/-- Fixed source margin, independent of all problem data, starting points and seeds. -/
def coarseTrajectoryB (Cstar : ℝ) : ℝ :=
  1 + 16 / trajKLThreshold + 3*Real.sqrt 3*coarseTrajectoryA*Cstar +
    coarseTrajectoryA^2*Cstar^2 + 7*coarseTrajectoryE^2 + 100000000 + 220

theorem coarseTrajectoryA_pos : 0 < coarseTrajectoryA := by
  have hC : 0 < interpolationRemainderConstant 2 :=
    lt_of_lt_of_le (by norm_num) one_le_interpolationRemainderConstant_two
  unfold coarseTrajectoryA
  positivity

theorem coarseTrajectoryB_one_le {Cstar : ℝ} (hC : 0 ≤ Cstar) : 1 ≤ coarseTrajectoryB Cstar := by
  have hq := trajKLThreshold_pos
  have ha := coarseTrajectoryA_pos
  unfold coarseTrajectoryB coarseTrajectoryE
  have h1 : 0 ≤ 16 / trajKLThreshold := by positivity
  have h2 : 0 ≤ 3*Real.sqrt 3*coarseTrajectoryA*Cstar := by positivity
  have h3 : 0 ≤ coarseTrajectoryA^2*Cstar^2 := by positivity
  linarith

/-- All named physical-count and analytic source margins are constants-only. -/
def CoarseTrajectoryCalibration (c : Constants) (Cstar : ℝ) : Prop :=
  PrecorrectorCalibration c ∧ 4 ≤ c.CL2 ∧
    2 * coarseTrajectoryB Cstar * (c.C0+1)^3 ≤ c.CL1

/-- Raise CL2 first, recompute predecessor dependencies, and raise CL1 last. -/
def calibrateCoarseTrajectory (c : Constants) (Cstar : ℝ) : Constants :=
  let powers : Constants := {c with
    CL2 := max c.CL2 4
    one_le_CL2 := c.one_le_CL2.trans (le_max_left _ _)}
  let full := calibratePrecorrector powers
  {full with
    CL1 := max full.CL1 (2*coarseTrajectoryB Cstar*(c.C0+1)^3)
    one_le_CL1 := full.one_le_CL1.trans (le_max_left _ _)}

theorem calibrateCoarseTrajectory_calibrated (c : Constants) (Cstar : ℝ) :
    CoarseTrajectoryCalibration (calibrateCoarseTrajectory c Cstar) Cstar := by
  let powers : Constants := {c with
    CL2 := max c.CL2 4
    one_le_CL2 := c.one_le_CL2.trans (le_max_left _ _)}
  have hf := calibratePrecorrector_calibrated powers
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact hf.1.1
  · exact hf.1.2.trans (le_max_left _ _)
  · exact hf.2.1
  · exact hf.2.2.trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

theorem calibrateCoarseTrajectory_preserves (c : Constants) (Cstar : ℝ) :
    (calibrateCoarseTrajectory c Cstar).C0 = c.C0 ∧
      (calibrateCoarseTrajectory c Cstar).CT = c.CT ∧
      (calibrateCoarseTrajectory c Cstar).Cclip = c.Cclip ∧
      (calibrateCoarseTrajectory c Cstar).ca = c.ca := ⟨rfl,rfl,rfl,rfl⟩

theorem calibrateCoarseTrajectory_ge (c : Constants) (Cstar : ℝ) :
    c.CL2 ≤ (calibrateCoarseTrajectory c Cstar).CL2 ∧
      c.Cloc ≤ (calibrateCoarseTrajectory c Cstar).Cloc ∧
      c.CW ≤ (calibrateCoarseTrajectory c Cstar).CW ∧
      c.CL1 ≤ (calibrateCoarseTrajectory c Cstar).CL1 := by
  refine ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, ?_⟩
  exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

namespace Common
/-- The actual source node count is dominated before any data-dependent proof is used. -/
theorem coarseTrajectory_B_mul_J_cube_le (p : Common) {Cstar : ℝ} (hC : 0 ≤ Cstar)
    (hc : CoarseTrajectoryCalibration p.constants Cstar) :
    coarseTrajectoryB Cstar * (p.J:ℝ)^3 ≤ p.L2 := by
  have hB : 0 ≤ coarseTrajectoryB Cstar :=
    le_trans (by norm_num) (coarseTrajectoryB_one_le hC)
  have hcoef : 2*coarseTrajectoryB Cstar*(p.constants.C0+1)^3 ≤ p.L1 :=
    hc.2.2.trans p.reservation_CL1_le_L1
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p.J) p.dispatch_J_le 3
  have hm := mul_le_mul_of_nonneg_left hpow hB
  have hcub := mul_le_mul_of_nonneg_right hcoef (pow_nonneg p.L1_pos.le 3)
  have hb : coarseTrajectoryB Cstar * (p.J:ℝ)^3 ≤ p.L1^4 := by
    rw [mul_pow] at hm
    nlinarith [mul_nonneg hB (pow_nonneg (Nat.cast_nonneg p.J) 3)]
  exact hb.trans (pow_le_pow_right₀ p.one_lt_L1.le hc.2.1)
end Common
end SqrtDiffusion.Parameters
