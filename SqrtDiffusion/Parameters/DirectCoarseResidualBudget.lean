import SqrtDiffusion.Parameters.DirectCoarseResidualCalibration
import SqrtDiffusion.Parameters.ReservationLogBounds
import SqrtDiffusion.Parameters.CoarseTrajectoryScale

/-! # Actual source logarithmic budgets for the direct coarse residual

All quantities are the literal original schedule definitions. The compatible
constants-only choice precedes data; no residual or convergence is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Algorithm.Execution

theorem directCoarseResidualPrefactor_one_le : 1≤directCoarseResidualPrefactor := by
  have hs : 1≤Real.sqrt (6*interpolationRemainderConstant 2) := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ)≤6*interpolationRemainderConstant 2 by
      linarith [one_le_interpolationRemainderConstant_two])
    simpa using h
  unfold directCoarseResidualPrefactor
  nlinarith

theorem coarseStartupMeanConstant_one_le : 1≤coarseStartupMeanConstant := by
  have hs : Real.sqrt (1/32:ℝ)≤1 := by
    simpa using Real.sqrt_le_sqrt (show (1/32:ℝ)≤1 by norm_num)
  unfold coarseStartupMeanConstant
  apply (le_div_iff₀ (by positivity : 0<(1/32:ℝ)*Real.sqrt (1/32:ℝ))).2
  nlinarith

theorem directCoarseResidualRate_le_log_two : directCoarseResidualRate≤Real.log 2 :=
  Real.log_le_log (by norm_num) (by norm_num)

namespace Common
variable (p : Common)

/-- Unlike log L1 <= L1, this keeps the final absolute choice visible. -/
theorem directResidual_log_L1_le : Real.log p.L1≤Real.log p.constants.CL1+p.L0 := by
  rw [L1,Real.log_mul (by linarith [p.constants.one_le_CL1]) (ne_of_gt p.L0_pos)]
  linarith [Real.log_le_sub_one_of_pos p.L0_pos]

theorem directResidual_log_d1_le : Real.log p.d1≤p.L0+Real.log 2+Real.log p.L1 := by
  have hd : p.d1≤(p.problem.d:ℝ)*(2*p.L1) := p.reservation_d1_le.trans
    (mul_le_mul_of_nonneg_left (by linarith [p.one_lt_L1]) (Nat.cast_nonneg _))
  have hb := Real.log_le_log p.d1_pos hd
  have hL := p.L1_pos
  rw [Real.log_mul (ne_of_gt p.reservation_d_pos) (by positivity : 2*p.L1≠0),
    Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt p.L1_pos)] at hb
  linarith [p.reservation_log_inputs.1]

theorem directResidual_log_J_le : Real.log (p.J:ℝ)≤Real.log (p.constants.C0+1)+Real.log p.L1 := by
  have hj : (0:ℝ)<p.J := by exact_mod_cast p.J_pos
  have hb := Real.log_le_log hj p.dispatch_J_le
  rwa [Real.log_mul (by linarith [p.constants.one_le_C0]) (ne_of_gt p.L1_pos)] at hb

variable {Cstar : ℝ} (hc : DirectCoarseResidualCalibration p.constants Cstar)
include hc

private theorem directResidual_log_allocation {C B r : ℝ} (hC : 0≤C) (hB : 0≤B)
    (hBcap : B≤directCoarseResidualLogCoefficient p.constants)
    (hA : C+B+r≤directCoarseResidualLogConstant p.constants) :
    C+B*Real.log p.L1+r*p.L0≤directCoarseResidualRate*(p.J:ℝ) := by
  have hlog : 0≤Real.log p.constants.CL1 := Real.log_nonneg p.constants.one_le_CL1
  have hsmall : 0≤C+B*Real.log p.constants.CL1 := by positivity
  have hL0 := p.one_lt_L0.le
  have hmul := mul_le_mul_of_nonneg_left p.directResidual_log_L1_le hB
  have hconst := mul_le_mul_of_nonneg_left hL0 hsmall
  have hcap := mul_le_mul_of_nonneg_right hBcap hlog
  have hfull : C+B+r+B*Real.log p.constants.CL1≤
      directCoarseResidualLogConstant p.constants+
        directCoarseResidualLogCoefficient p.constants*Real.log p.constants.CL1 := by linarith
  calc _ ≤(C+B*Real.log p.constants.CL1)*p.L0+(B+r)*p.L0 := by nlinarith
       _ = (C+B+r+B*Real.log p.constants.CL1)*p.L0 := by ring
       _ ≤(directCoarseResidualLogConstant p.constants+
          directCoarseResidualLogCoefficient p.constants*Real.log p.constants.CL1)*p.L0 :=
          mul_le_mul_of_nonneg_right hfull p.L0_pos.le
       _ ≤(directCoarseResidualRate*p.constants.C0*p.constants.CL1)*p.L0 :=
          mul_le_mul_of_nonneg_right hc.2 p.L0_pos.le
       _ = directCoarseResidualRate*(p.constants.C0*p.L1) := by rw [L1]; ring
       _ ≤_ := mul_le_mul_of_nonneg_left p.J_bounds.1 directCoarseResidualRate_pos.le

theorem directResidual_panel_log_budget :
    Real.log (4*directCoarseResidualPrefactor)+3*Real.log (p.J:ℝ)+Real.log p.d1/2+
      2*Real.log p.L2≤directCoarseResidualRate*(p.J:ℝ) := by
  let C := Real.log (4*directCoarseResidualPrefactor)+3*Real.log (p.constants.C0+1)+Real.log 2/2
  let B := (7/2:ℝ)+2*(p.constants.CL2:ℝ)
  have hC : 0≤C := by
    have h1 := Real.log_nonneg (show 1≤4*directCoarseResidualPrefactor by
      linarith [directCoarseResidualPrefactor_one_le])
    have h2 := Real.log_nonneg (show 1≤p.constants.C0+1 by linarith [p.constants.one_le_C0])
    have h3 := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
    dsimp [C]; positivity
  have hA : C+B+(1/2:ℝ)≤directCoarseResidualLogConstant p.constants := by
    calc _ = Real.log (4*directCoarseResidualPrefactor)+3*Real.log (p.constants.C0+1)+
           Real.log 2/2+4+2*(p.constants.CL2:ℝ) := by dsimp [C,B]; ring
         _ ≤_ := le_max_left _ _
  have hb := directResidual_log_allocation p hc hC (show 0≤B by dsimp [B]; positivity)
    (show B≤directCoarseResidualLogCoefficient p.constants by rfl) hA
  have hj := p.directResidual_log_J_le
  have hd := p.directResidual_log_d1_le
  apply le_trans (b := C+B*Real.log p.L1+(1/2:ℝ)*p.L0) ?_ hb
  rw [L2,Real.log_pow]
  dsimp [C,B]
  nlinarith

theorem directResidual_startup_log_budget :
    Real.log (256*coarseStartupMeanConstant)+3*Real.log p.d1/2+2*Real.log p.L2≤
      Real.log 2*(p.J:ℝ) := by
  let C := Real.log (256*coarseStartupMeanConstant)+3*Real.log 2/2
  let B := (3/2:ℝ)+2*(p.constants.CL2:ℝ)
  have hC : 0≤C := by
    have h1 := Real.log_nonneg (show 1≤256*coarseStartupMeanConstant by
      linarith [coarseStartupMeanConstant_one_le])
    have h2 := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
    dsimp [C]; positivity
  have hA : C+B+(3/2:ℝ)≤directCoarseResidualLogConstant p.constants := by
    calc _ = Real.log (256*coarseStartupMeanConstant)+3*Real.log 2/2+3+2*(p.constants.CL2:ℝ) :=
            by dsimp [C,B]; ring
         _ ≤_ := (le_max_left _ _).trans (le_max_right _ _)
  have hb := directResidual_log_allocation p hc hC (show 0≤B by dsimp [B]; positivity)
    (show B≤directCoarseResidualLogCoefficient p.constants by
      dsimp [B,directCoarseResidualLogCoefficient]; linarith) hA
  have hd := p.directResidual_log_d1_le
  calc _ ≤C+B*Real.log p.L1+(3/2:ℝ)*p.L0 := by
            rw [L2,Real.log_pow]; dsimp [C,B]; nlinarith
       _ ≤directCoarseResidualRate*(p.J:ℝ) := hb
       _ ≤_ := mul_le_mul_of_nonneg_right directCoarseResidualRate_le_log_two (Nat.cast_nonneg _)

theorem directResidual_radius_log_budget :
    Real.log (16/eulerTiltCommonRadius (1/32))+Real.log p.d1≤Real.log 2*(p.J:ℝ) := by
  have hr := eulerTiltCommonRadius_pos (by norm_num : (0:ℝ)<1/32)
  have hr1 := eulerTiltCommonRadius_le_one (1/32:ℝ)
  let C := Real.log (32/eulerTiltCommonRadius (1/32))
  have hC : 0≤C := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))
  have hA : C+1+1≤directCoarseResidualLogConstant p.constants := by
    unfold directCoarseResidualLogConstant
    calc _ = Real.log (32/eulerTiltCommonRadius (1/32))+2 := by dsimp [C]; ring
         _ ≤_ := (le_max_right _ _).trans (le_max_right _ _)
  have hb := directResidual_log_allocation p hc hC (by norm_num : (0:ℝ)≤1)
    (by unfold directCoarseResidualLogCoefficient
        have hn : (0:ℝ)≤p.constants.CL2 := Nat.cast_nonneg _
        linarith) hA
  have he : Real.log (16/eulerTiltCommonRadius (1/32))+Real.log 2=C := by
    rw [←Real.log_mul (by positivity : (16:ℝ)/eulerTiltCommonRadius (1/32)≠0)
      (by norm_num : (2:ℝ)≠0)]
    congr 1
    ring
  calc _ ≤C+1*Real.log p.L1+1*p.L0 := by linarith [p.directResidual_log_d1_le]
       _ ≤directCoarseResidualRate*(p.J:ℝ) := hb
       _ ≤_ := mul_le_mul_of_nonneg_right directCoarseResidualRate_le_log_two (Nat.cast_nonneg _)

/-- Actual panel allocation, with the source count and no assumed residual norm. -/
theorem directResidual_panel_budget :
    directCoarseResidualPrefactor*(p.J:ℝ)^3*Real.sqrt p.d1/(26/25:ℝ)^p.J≤1/(4*p.L2^2) := by
  have hj : (0:ℝ)<p.J := by exact_mod_cast p.J_pos
  have hd := p.d1_pos
  have hL := p.L2_pos
  have hC : 0<directCoarseResidualPrefactor := lt_of_lt_of_le zero_lt_one directCoarseResidualPrefactor_one_le
  have hnumpos : 0<4*directCoarseResidualPrefactor*(p.J:ℝ)^3*Real.sqrt p.d1*p.L2^2 := by positivity
  have hlog : Real.log (4*directCoarseResidualPrefactor*(p.J:ℝ)^3*Real.sqrt p.d1*p.L2^2)≤
      Real.log ((26/25:ℝ)^p.J) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_sqrt hd.le,
      Real.log_pow,Real.log_pow]
    have hb := directResidual_panel_log_budget p hc
    unfold directCoarseResidualRate at hb
    nlinarith
  have hb := (Real.log_le_log_iff hnumpos (by positivity : 0<(26/25:ℝ)^p.J)).mp hlog
  apply (div_le_div_iff₀ (by positivity : 0<(26/25:ℝ)^p.J) (by positivity : 0<4*p.L2^2)).2
  nlinarith

/-- Actual startup allocation at the same original count. -/
theorem directResidual_startup_budget :
    64*coarseStartupMeanConstant*p.d1*Real.sqrt p.d1/(2:ℝ)^p.J≤1/(4*p.L2^2) := by
  have hd := p.d1_pos
  have hL := p.L2_pos
  have hC : 0<coarseStartupMeanConstant := coarseStartupMeanConstant_pos
  have hnumpos : 0<256*coarseStartupMeanConstant*p.d1*Real.sqrt p.d1*p.L2^2 := by positivity
  have hlog : Real.log (256*coarseStartupMeanConstant*p.d1*Real.sqrt p.d1*p.L2^2)≤
      Real.log ((2:ℝ)^p.J) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_sqrt hd.le,Real.log_pow,Real.log_pow]
    nlinarith [directResidual_startup_log_budget p hc]
  have hb := (Real.log_le_log_iff hnumpos (by positivity : 0<(2:ℝ)^p.J)).mp hlog
  apply (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^p.J) (by positivity : 0<4*p.L2^2)).2
  nlinarith

/-- The local posterior radius covers the whole actual startup interval. -/
theorem directResidual_radius_budget :
    16*p.d1/(2:ℝ)^p.J≤eulerTiltCommonRadius (1/32) := by
  have hr := eulerTiltCommonRadius_pos (by norm_num : (0:ℝ)<1/32)
  have hd := p.d1_pos
  have hnumpos : 0<(16:ℝ)/eulerTiltCommonRadius (1/32)*p.d1 := by positivity
  have hlog : Real.log ((16:ℝ)/eulerTiltCommonRadius (1/32)*p.d1)≤Real.log ((2:ℝ)^p.J) := by
    rw [Real.log_mul (by positivity) (ne_of_gt hd),Real.log_pow]
    nlinarith [directResidual_radius_log_budget p hc]
  have hb := (Real.log_le_log_iff hnumpos (by positivity : 0<(2:ℝ)^p.J)).mp hlog
  have he : (16:ℝ)/eulerTiltCommonRadius (1/32)*p.d1=16*p.d1/eulerTiltCommonRadius (1/32) := by ring
  rw [he] at hb
  have hh := (div_le_iff₀ hr).mp hb
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^p.J)).2
  nlinarith

end Common

namespace ExactSchedule
variable {c : Constants} {data : ProblemData} (p : ExactSchedule c data)

/-- The smallest actual coarse epsilon is L2^-2; this is derived, not its definition. -/
theorem directResidual_epsilon_lower {h : ℝ} (hlo : p.hF≤h) (hhi : h≤p.hC) :
    1/p.common.L2^2≤p.epsilon h := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have ht := p.tolerance_pos h
  have hm := mul_le_mul_of_nonneg_right hhi ht.le
  have he : (1/p.common.L2^2)^2=1/p.common.L2^4 := by ring
  apply (sq_le_sq₀ (by positivity : 0≤1/p.common.L2^2) (p.epsilon_pos h).le).mp
  rw [he,p.epsilon_sq,←p.step_mul_tolerance_eq hh hlo]
  exact hm

end ExactSchedule
end SqrtDiffusion.Parameters
