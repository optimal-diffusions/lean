import SqrtDiffusion.Parameters.DirectCoarseResidualBudget
import SqrtDiffusion.Predictor.PicardContractionLog

/-! # An absolute polynomial derivative budget for the direct coarse candidate

The exponent is fixed using the absolute interpolation constant alone,
before C0, CL2 and the final CL1 choice. No problem data enters its definition.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Predictor

def directCoarseOmegaCoefficient : ℝ := 1280*Real.sqrt (6*interpolationRemainderConstant 2)
def directCoarseOmegaExponent : ℕ := 5+⌈directCoarseOmegaCoefficient⌉₊

namespace Common
variable (p : Common) (hc : PrecorrectorCalibration p.constants)
include hc

theorem directOmega_two_le_L1 : 2≤p.L1 := by
  have hq := hc.2.2.trans p.reservation_CL1_le_L1
  have hc0 : 2≤p.constants.C0+1 := by linarith [p.constants.one_le_C0]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hc0 4
  norm_num at hp
  linarith

theorem directOmega_J_le : (p.J:ℝ)≤p.L1^2 := by
  have hq := hc.2.2.trans p.reservation_CL1_le_L1
  have hc0 : 1≤p.constants.C0+1 := by linarith [p.constants.one_le_C0]
  have hp : p.constants.C0+1≤(p.constants.C0+1)^4 := le_self_pow₀ hc0 (by decide)
  have ha : p.constants.C0+1≤p.L1 := by linarith
  exact p.dispatch_J_le.trans (by nlinarith [p.L1_pos])

theorem directOmega_lebesgue_le : lebesgueLog (p.J-1)≤10*p.L1 := by
  have hJ0 : (0:ℝ)<p.J := by exact_mod_cast p.J_pos
  have hsub : ((p.J-1:ℕ):ℝ)≤(p.J:ℝ) := by exact_mod_cast Nat.sub_le p.J 1
  have hsub0 : (0:ℝ)<(p.J-1:ℕ) := by exact_mod_cast (show 0<p.J-1 by have := p.two_le_J; omega)
  have hlog := Real.log_le_log hsub0 hsub
  have hlogJ := Real.log_le_log hJ0 (p.directOmega_J_le hc)
  rw [Real.log_pow] at hlogJ
  norm_num only [Nat.cast_ofNat] at hlogJ
  have hlogL := Real.log_le_sub_one_of_pos p.L1_pos
  have hL := p.directOmega_two_le_L1 hc
  unfold lebesgueLog
  linarith

theorem directOmega_coefficient_le : directCoarseOmegaCoefficient≤p.L1^⌈directCoarseOmegaCoefficient⌉₊ := by
  have hceil : directCoarseOmegaCoefficient≤(⌈directCoarseOmegaCoefficient⌉₊:ℝ) := Nat.le_ceil _
  have htwo : (⌈directCoarseOmegaCoefficient⌉₊:ℝ)≤(2:ℝ)^⌈directCoarseOmegaCoefficient⌉₊ := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ⌈directCoarseOmegaCoefficient⌉₊)).le
  exact hceil.trans (htwo.trans (pow_le_pow_left₀ (by norm_num) (p.directOmega_two_le_L1 hc) _))

/-- Source Omega uses a single absolute exponent, with no factor depending on dimension or C0. -/
theorem directOmega_field_bound (L : ℝ) :
    lebesgueLog (p.J-1)*coarseTrajectoryFieldBound p.J p.L2 L≤
      p.L1^directCoarseOmegaExponent*Real.sqrt (L/p.L2) := by
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤p.J) (p.directOmega_J_le hc) 2
  have hlog := p.directOmega_lebesgue_le hc
  have hL : 0≤p.L1 := p.L1_pos.le
  have hroot : 0≤Real.sqrt (6*interpolationRemainderConstant 2) := Real.sqrt_nonneg _
  have hbase : 0≤coarseTrajectoryFieldBound p.J p.L2 L := by unfold coarseTrajectoryFieldBound; positivity
  calc
    _ ≤ (10*p.L1)*coarseTrajectoryFieldBound p.J p.L2 L := mul_le_mul_of_nonneg_right hlog hbase
    _ ≤ directCoarseOmegaCoefficient*p.L1^5*Real.sqrt (L/p.L2) := by
      unfold coarseTrajectoryFieldBound directCoarseOmegaCoefficient
      nlinarith [mul_le_mul_of_nonneg_left hsq
        (show 0≤1280*p.L1*Real.sqrt (6*interpolationRemainderConstant 2)*Real.sqrt (L/p.L2) by positivity)]
    _ ≤ p.L1^⌈directCoarseOmegaCoefficient⌉₊*p.L1^5*Real.sqrt (L/p.L2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.directOmega_coefficient_le hc)
        (pow_nonneg p.L1_pos.le 5)) (Real.sqrt_nonneg _)
    _ = _ := by rw [←pow_add]; unfold directCoarseOmegaExponent; congr 2; omega
end Common
end SqrtDiffusion.Parameters
