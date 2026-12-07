import SqrtDiffusion.Parameters.RetainedCalibrationMargins
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget

/-! # Constants-before-data calibration for the retained real-variable comparison (Track D)

Manuscript `main_upper_v2.tex`: `prop:approximate-exact-counterpart`, `lem:trajectory-neighborhood`,
`lem:scaled-coefficient-bounds` and Appendix `app:parameters` ("Order of constants").  This file is the
retained analogue of `CoarseTrajectoryCalibration.lean`.

The retained comparison is a real-variable argument at the narrow ellipse parameter `ρ_J`
(`docs/implementation/T5-retained-comparison-plan.md`), so every `≲_log` of the manuscript's proof is
read through the generic loss `ℓ = Kl 𝔏₁^ml` of `RetainedAnalysis` (the fixed certificate constants and
the `𝔏₁^C` factors are `≤ ℓ`; the consumer takes `Kl` at least as large as the fixed constants of the
exact-score certificates).  One explicit source margin `retainedTrajScaleB Cs cρ` collects the numerals
of the budgets below; the calibration asks only for a **lower bound on `C_{𝔏₁}`**, so it is monotone
(`retainedTrajCal_mono_CL1`) and `calibrateRetainedTrajectory` raises `C_{𝔏₁}` and nothing else, as
`DirectCoarseResidualCalibration` does.

## Order of choice

`RetainedAnalysis` (`Kl, ml, θ, …, c_ρ`) and `C_*` ≺ `C₀` ≺ `C_{𝔏₂}` ≺ `C_W, C_loc, C_clip` ≺ `C_{𝔏₁}`.
`C_{𝔏₂}` needs only `2(ml + C_Ω + 4) ≤ C_{𝔏₂}` (already in `RetainedCalibration`);
`C_{𝔏₁}` needs, besides `RetainedCalibration`, the single lower bound
`retainedTrajScaleB(C_*, c_ρ) · Kl² · (2 C₀)^6 ≤ C_{𝔏₁}`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Posterior

/-- The fixed source margin of the retained trajectory budgets, depending only on the constants
`C_*` and `c_ρ` (through `S = C_* e^{c_ρ}`), the Lean constant `C(2)` of the interpolation remainder and
the Lean KL threshold `trajKLThreshold`.  It is `≥ 10^12` and dominates `16/trajKLThreshold`, `C(2)`,
`S²` simultaneously (see `retainedTrajScaleB_terms`). -/
def retainedTrajScaleB (Cs cρ : ℝ) : ℝ :=
  1000000000000 * (1 + interpolationRemainderConstant 2) * (1 + (Cs * Real.exp cρ) ^ 2) *
    (1 + 16 / trajKLThreshold)

theorem retainedTrajScaleB_terms (Cs cρ : ℝ) :
    1000000000000 ≤ retainedTrajScaleB Cs cρ ∧
      1000000000000 * (16 / trajKLThreshold) ≤ retainedTrajScaleB Cs cρ ∧
      1000000000000 * (interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2) ≤
        retainedTrajScaleB Cs cρ ∧
      1000000000000 * (Cs * Real.exp cρ) ^ 2 ≤ retainedTrajScaleB Cs cρ := by
  have hq := trajKLThreshold_pos
  have hC : 1 ≤ interpolationRemainderConstant 2 := one_le_interpolationRemainderConstant_two
  have h16 : 0 ≤ 16 / trajKLThreshold := by positivity
  have hS : 0 ≤ (Cs * Real.exp cρ) ^ 2 := sq_nonneg _
  have hC0 : 0 ≤ interpolationRemainderConstant 2 := by linarith
  unfold retainedTrajScaleB
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hC0 hS, mul_nonneg h16 hS, mul_nonneg (mul_nonneg hC0 hS) h16,
      mul_nonneg hC0 h16]
  · nlinarith [mul_nonneg hC0 hS, mul_nonneg h16 hS, mul_nonneg (mul_nonneg hC0 hS) h16,
      mul_nonneg hC0 h16, mul_nonneg (mul_nonneg hC0 h16) hS]
  · nlinarith [mul_nonneg hC0 hS, mul_nonneg h16 hS, mul_nonneg (mul_nonneg hC0 hS) h16,
      mul_nonneg hC0 h16, mul_nonneg (mul_nonneg hC0 h16) hS]
  · nlinarith [mul_nonneg hC0 hS, mul_nonneg h16 hS, mul_nonneg (mul_nonneg hC0 hS) h16,
      mul_nonneg hC0 h16, mul_nonneg (mul_nonneg hC0 h16) hS]

theorem retainedTrajScaleB_nonneg (Cs cρ : ℝ) : 0 ≤ retainedTrajScaleB Cs cρ :=
  le_trans (by norm_num) (retainedTrajScaleB_terms Cs cρ).1

/-- **The numerical calibration** (constants only; no data, no execution, no analytic margin): the
retained calibration of `RetainedCalibration.lean` together with one explicit lower bound on
`C_{𝔏₁}`, which makes the retained trajectory budget `B ℓ² J⁶ ≤ 𝔏₂` hold
(`Common.retainedTrajScale_budget`). -/
def RetainedTrajectoryCalibration (c : Constants) (A : RetainedAnalysis) (Cs : ℝ) : Prop :=
  RetainedCalibration c A ∧
    retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * c.C0) ^ 6 ≤ c.CL1

/-- Source order: everything of `calibrateRetained` first, then `C_{𝔏₁}` raised last. -/
def calibrateRetainedTrajectory (c : Constants) (A : RetainedAnalysis) (Cs : ℝ) : Constants :=
  let base := calibrateRetained c A
  {base with
    CL1 := max base.CL1 (retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * c.C0) ^ 6)
    one_le_CL1 := base.one_le_CL1.trans (le_max_left _ _)}

theorem calibrateRetainedTrajectory_calibrated (c : Constants) (A : RetainedAnalysis) (Cs : ℝ) :
    RetainedTrajectoryCalibration (calibrateRetainedTrajectory c A Cs) A Cs := by
  have hb := calibrateRetained_calibrated c A
  refine ⟨retainedCal_mono_CL1 hb (calibrateRetainedTrajectory c A Cs) rfl rfl rfl rfl rfl rfl
    (le_max_left _ _), ?_⟩
  have e0 : (calibrateRetainedTrajectory c A Cs).C0 = c.C0 := rfl
  change retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * (calibrateRetainedTrajectory c A Cs).C0) ^ 6 ≤
    max (calibrateRetained c A).CL1 (retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * c.C0) ^ 6)
  rw [e0]
  exact le_max_right _ _

/-- Raising `C_{𝔏₁}` (and nothing else) keeps the calibration. -/
theorem retainedTrajCal_mono_CL1 {c : Constants} {A : RetainedAnalysis} {Cs : ℝ}
    (hc : RetainedTrajectoryCalibration c A Cs) (c' : Constants) (h0 : c'.C0 = c.C0)
    (h2 : c'.CL2 = c.CL2) (hcl : c'.Cclip = c.Cclip) (hT : c'.CT = c.CT) (hW : c'.CW = c.CW)
    (hloc : c'.Cloc = c.Cloc) (h1 : c.CL1 ≤ c'.CL1) : RetainedTrajectoryCalibration c' A Cs := by
  refine ⟨retainedCal_mono_CL1 hc.1 c' h0 h2 hcl hT hW hloc h1, ?_⟩
  rw [h0]
  exact hc.2.trans h1

theorem calibrateRetainedTrajectory_preserves (c : Constants) (A : RetainedAnalysis) (Cs : ℝ) :
    (calibrateRetainedTrajectory c A Cs).C0 = c.C0 ∧
      (calibrateRetainedTrajectory c A Cs).CT = c.CT ∧
      (calibrateRetainedTrajectory c A Cs).Cclip = c.Cclip ∧
      (calibrateRetainedTrajectory c A Cs).ca = c.ca ∧
      (calibrateRetainedTrajectory c A Cs).Cloc = c.Cloc := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem calibrateRetainedTrajectory_ge (c : Constants) (A : RetainedAnalysis) (Cs : ℝ) :
    c.CL2 ≤ (calibrateRetainedTrajectory c A Cs).CL2 ∧
      c.CW ≤ (calibrateRetainedTrajectory c A Cs).CW ∧
      c.CL1 ≤ (calibrateRetainedTrajectory c A Cs).CL1 := by
  obtain ⟨h2, hW, h1⟩ := calibrateRetained_ge c A
  exact ⟨h2, hW, h1.trans (le_max_left _ _)⟩

namespace Common
variable (p : Common) (A : RetainedAnalysis)

/-- **The retained trajectory budget** `B ℓ² J⁶ ≤ 𝔏₂` with `ℓ = Kl 𝔏₁^ml` the generic loss and
`J = ⌈C₀𝔏₁⌉` the node count: `J ≤ 2C₀𝔏₁`, hence `B ℓ² J⁶ ≤ B Kl² (2C₀)⁶ 𝔏₁^{2ml+6} ≤ 𝔏₁^{2ml+7} ≤
𝔏₁^{C_{𝔏₂}} = 𝔏₂` for `C_{𝔏₂} ≥ 2ml + 8`. -/
theorem retainedTrajScale_budget {Cs : ℝ} (hc : RetainedTrajectoryCalibration p.constants A Cs) :
    retainedTrajScaleB Cs A.cRho * ((A.Kl * p.L1 ^ A.ml) ^ 2 * (p.J : ℝ) ^ 6) ≤ p.L2 := by
  have hB := retainedTrajScaleB_nonneg Cs A.cRho
  have hL1 := p.one_lt_L1
  have hJ0 : (0 : ℝ) ≤ p.J := Nat.cast_nonneg _
  have hJ : (p.J : ℝ) ≤ 2 * (p.constants.C0 * p.L1) := p.retainedCal_J_le
  have hJ6 : (p.J : ℝ) ^ 6 ≤ (2 * p.constants.C0) ^ 6 * p.L1 ^ 6 := by
    calc (p.J : ℝ) ^ 6 ≤ (2 * (p.constants.C0 * p.L1)) ^ 6 := pow_le_pow_left₀ hJ0 hJ 6
      _ = _ := by ring
  have hKl := A.one_le_Kl
  have hcoef : retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * p.constants.C0) ^ 6 ≤ p.L1 :=
    hc.2.trans p.reservation_CL1_le_L1
  have h1 : retainedTrajScaleB Cs A.cRho * ((A.Kl * p.L1 ^ A.ml) ^ 2 * (p.J : ℝ) ^ 6) ≤
      (retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * p.constants.C0) ^ 6) *
        p.L1 ^ (2 * A.ml + 6) := by
    calc _ ≤ retainedTrajScaleB Cs A.cRho * ((A.Kl * p.L1 ^ A.ml) ^ 2 *
          ((2 * p.constants.C0) ^ 6 * p.L1 ^ 6)) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact mul_le_mul_of_nonneg_left hJ6 (by positivity)
      _ = _ := by ring
  have h2 : (retainedTrajScaleB Cs A.cRho * A.Kl ^ 2 * (2 * p.constants.C0) ^ 6) *
      p.L1 ^ (2 * A.ml + 6) ≤ p.L1 * p.L1 ^ (2 * A.ml + 6) :=
    mul_le_mul_of_nonneg_right hcoef (by positivity)
  have h3 : p.L1 * p.L1 ^ (2 * A.ml + 6) ≤ p.L2 := by
    have hCL2 : 2 * (A.ml + A.COmega + 4) ≤ p.constants.CL2 := hc.1.2.1
    have hle : 2 * A.ml + 7 ≤ p.constants.CL2 := by omega
    calc p.L1 * p.L1 ^ (2 * A.ml + 6) = p.L1 ^ (2 * A.ml + 7) := by ring
      _ ≤ p.L1 ^ p.constants.CL2 := pow_le_pow_right₀ hL1.le hle
      _ = p.L2 := rfl
  exact h1.trans (h2.trans h3)

end Common
end SqrtDiffusion.Parameters
