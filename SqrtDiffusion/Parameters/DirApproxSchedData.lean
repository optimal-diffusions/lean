import SqrtDiffusion.Parameters.RetainedCalibrationResidual
import SqrtDiffusion.Parameters.DirectCoarseResidualBudget
import SqrtDiffusion.Parameters.DirectFineResidualCalibration
import SqrtDiffusion.Parameters.DirApproxSchedMargins
import SqrtDiffusion.Parameters.SchedBridgeScales
import SqrtDiffusion.Tests.ApproxMoment.Decision
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy

/-! # Admissible parameters of the direct approximate-score step under `eq:schedule`

Gap E of `docs/implementation/T5-direct-propagation.md`; plan and table of hypotheses in
`docs/implementation/T5-sched-calibration.md`.

`DirApproxSchedData` bundles

* the schedule `eq:schedule` (`ReferenceSchedule c data`, whose `common` carries `L0, L1 = C_{L1} L0,
  L2 = L1^{C_{L2}}, d1, d2, J = K_Pic = J_cov = ⌈C0 L1⌉` and `J_val = ⌈C0 L1²⌉ = Common.retainedCalJval`);
* the free absolute constants of the direct step `DirApproxConsts` (fixed before `C_0`, as in
  `app:parameters`: `C_*`, the test factors, `c_cov`, tail multipliers, the local moment constants of the fine
  step) and the free analysis constants `RetainedAnalysis` (`c_ρ = A.cRho`, `C_grid`, `C_L`, `C_est`, `K_est`,
  the generic loss `K_l 𝔏₁^{m_l}`, the fraction `θ`, `C_Ω`);
* the numerical calibration `DirApproxCalibration c A X`: the existing `RetainedCalibration`,
  `DirectCoarseResidualCalibration` and `DirectFineResidualCalibration` (all predicates on `Constants`) plus the
  extra lower bounds on `C_{L1}` recorded in `DirApproxExtra`;
* `DirApproxAnalysisBounds A X`: lower bounds on the loss `K_l`, upper bound on `θ` (the analysis constants are
  chosen before `C_0`, `C_{L2}`, `C_{L1}`).

No hypothesis asserts a margin of the schedule: the margins are the conclusions of the sibling files.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

/-- Free absolute constants of the direct approximate-score step (the Lean `DirPropConsts`,
`DirPropMixedConsts`, `DirApproxParams`).  Chosen first, with the ranges of the note. -/
structure DirApproxConsts where
  /-- auxiliary-point constant `C_*` -/
  Cstar : ℝ
  /-- critical factor `κ` of the second moment test (hull constant: `κ ≤ 3/11`) -/
  κ : ℝ
  /-- critical factor of the mixed-time Jeffreys test -/
  κmix : ℝ
  /-- `c_cov` of `eq:prescribed-score-error` -/
  cCov : ℝ
  /-- tail multipliers: retained probe, anchor -/
  κp : ℝ
  κA : ℝ
  /-- moment constants `(c_m, C_m)` of `eq:local-moments` for the fine step -/
  cm : ℝ
  Cm : ℝ
  Cstar_ge : 32 ≤ Cstar
  κ_pos : 0 < κ
  κ_le : κ ≤ 3 / 11
  κmix_pos : 0 < κmix
  κmix_le : κmix ≤ 2
  cCov_pos : 0 < cCov
  cCov_le : cCov ≤ κ / 12
  κp_gt : 1 < κp
  κA_gt : 1 < κA
  cm_pos : 0 < cm
  Cm_ge : 1 ≤ Cm

/-- The conditioning coefficient of the second moment stages (`c = 1/32`, `C₀ = 1`, rate `1`). -/
def dirApproxCoef : ℝ := conditioningRadiusCoefficient (1 / 32) 1 1

/-- The conditioning coefficient of the mixed-time stage (`c₀/2 = 1/64`, `C₀ + c₀ = 33/32`, rate `1`). -/
def dirApproxCoefMixed : ℝ := conditioningRadiusCoefficient (1 / 32 / 2) (1 + 1 / 32) 1

/-- The precision thresholds of the second moment stages and of the mixed-time stage. -/
def dirApproxThr : ℝ := conditioningPrecisionThreshold (1 / 32) dirApproxCoef
def dirApproxThrMixed : ℝ := conditioningPrecisionThreshold (1 / 32 / 2) dirApproxCoefMixed

theorem one_le_dirApproxCoef : 1 ≤ dirApproxCoef :=
  (conditioningRadiusCoefficient_control (C₀ := 1) (rate := 1) (by norm_num : (0 : ℝ) < 1 / 32)).1

theorem one_le_dirApproxCoefMixed : 1 ≤ dirApproxCoefMixed :=
  (conditioningRadiusCoefficient_control (C₀ := 1 + 1 / 32) (rate := 1) (by norm_num : (0 : ℝ) < 1 / 32 / 2)).1

theorem dirApproxThr_pos : 0 < dirApproxThr :=
  conditioningPrecisionThreshold_pos (by norm_num) one_le_dirApproxCoef

theorem dirApproxThrMixed_pos : 0 < dirApproxThrMixed :=
  conditioningPrecisionThreshold_pos (by norm_num : (0 : ℝ) < 1 / 32 / 2) one_le_dirApproxCoefMixed

/-- Upper bound for the fraction `θ` of the analysis constants (smaller than every threshold the
absorptions must reach). -/
def dirApproxThetaMax (X : DirApproxConsts) : ℝ :=
  min dirApproxThr (min dirApproxThrMixed (min (1 / 64) (min (X.κ / 16) (1 / 4))))

theorem dirApproxThetaMax_pos (X : DirApproxConsts) : 0 < dirApproxThetaMax X := by
  unfold dirApproxThetaMax
  have := X.κ_pos
  have := dirApproxThr_pos
  have := dirApproxThrMixed_pos
  refine lt_min ‹_› (lt_min ‹_› (lt_min (by norm_num) (lt_min (by positivity) (by norm_num))))

/-- The size parameter of the absolute coefficients. -/
def dirApproxM (X : DirApproxConsts) : ℝ :=
  1 + X.κp + X.κA + 1 / X.κ + dirApproxCoef + dirApproxCoefMixed + X.Cstar + X.cm + X.Cm + 1 / X.cm

theorem dirApproxM_ge (X : DirApproxConsts) :
    1 ≤ dirApproxM X ∧ X.κp ≤ dirApproxM X ∧ X.κA ≤ dirApproxM X ∧ 1 / X.κ ≤ dirApproxM X ∧
      dirApproxCoef ≤ dirApproxM X ∧ dirApproxCoefMixed ≤ dirApproxM X ∧ X.Cstar ≤ dirApproxM X ∧
      X.cm ≤ dirApproxM X ∧ X.Cm ≤ dirApproxM X ∧ 1 / X.cm ≤ dirApproxM X := by
  have h1 : 0 ≤ 1 / X.κ := by have := X.κ_pos; positivity
  have h2 : 0 ≤ 1 / X.cm := by have := X.cm_pos; positivity
  have h3 := one_le_dirApproxCoef
  have h4 := one_le_dirApproxCoefMixed
  have h5 := X.κp_gt
  have h6 := X.κA_gt
  have h7 := X.Cstar_ge
  have h8 := X.cm_pos
  have h9 := X.Cm_ge
  unfold dirApproxM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Lower bound for the generic loss coefficient `K_l` (every absolute coefficient of the absorptions below is
at most `10⁹ M`, hence at most this number). -/
def dirApproxKlMin (X : DirApproxConsts) : ℝ := (10 ^ 9 * dirApproxM X) ^ 6

theorem le_dirApproxKlMin' {X : DirApproxConsts} {K : ℝ} {n : ℕ} (hn : n ≤ 6)
    (hK : K ≤ (10 ^ 9 * dirApproxM X) ^ n) : K ≤ dirApproxKlMin X := by
  have h1 := (dirApproxM_ge X).1
  exact hK.trans (pow_le_pow_right₀ (by nlinarith) hn)

theorem le_dirApproxKlMin {X : DirApproxConsts} {K : ℝ} (hK : K ≤ 10 ^ 9 * dirApproxM X) :
    K ≤ dirApproxKlMin X :=
  le_dirApproxKlMin' (n := 1) (by norm_num) (by rwa [pow_one])

/-- Extra explicit lower bounds on `C_{L1}` (in terms of `C_{L2}`, `c_a`, `κ`), all monotone:
`e^{-𝔏₁} ≤ 1/(60 𝔏₂²)`, `e^{-3𝔏₁} ≤ a_h` (`hfloor`), `e^{-𝔏₁} ≤ κ/23` (`hE`). -/
def DirApproxExtra (c : Constants) (X : DirApproxConsts) : Prop :=
  64 * (c.CL2 : ℝ) ^ 2 ≤ c.CL1 ∧ (12 * (c.CL2 : ℝ) + 4) ^ 2 ≤ c.CL1 ∧ 2 * Real.log 60 ≤ c.CL1 ∧
    2 + Real.log (1 / c.ca) ≤ c.CL1 ∧ Real.log (23 / X.κ) ≤ c.CL1

/-- The numerical calibration of the direct approximate-score step. -/
def DirApproxCalibration (c : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) : Prop :=
  RetainedCalibration c A ∧ DirectCoarseResidualCalibration c X.Cstar ∧
    DirectFineResidualCalibration c X.cm X.Cm ∧ DirApproxExtra c X

/-- Lower and upper bounds on the free analysis constants (chosen first). -/
structure DirApproxAnalysisBounds (A : RetainedAnalysis) (X : DirApproxConsts) : Prop where
  Kl_ge : dirApproxKlMin X ≤ A.Kl
  Kest_le : A.Kest ≤ A.Kl
  ml_ge : 4 ≤ A.ml
  COmega_ge : A.ml + 4 ≤ A.COmega
  θ_le : A.θ ≤ dirApproxThetaMax X
  θ_le_fine : 32 * A.θ ≤ Posterior.fineLocalRadius X.cm X.Cm

/-- **Admissible parameters of the direct approximate-score step.** -/
structure DirApproxSchedData where
  c : Constants
  data : ProblemData
  sched : ReferenceSchedule c data
  A : RetainedAnalysis
  X : DirApproxConsts
  cal : DirApproxCalibration c A X
  bounds : DirApproxAnalysisBounds A X

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-! ### The schedule quantities -/

abbrev com : Common := S.sched.common
abbrev L1 : ℝ := S.sched.common.L1
abbrev L2 : ℝ := S.sched.common.L2
abbrev d1 : ℝ := S.sched.common.d1
abbrev d2 : ℝ := S.sched.common.d2
abbrev J : ℕ := S.sched.common.J
abbrev Jval : ℕ := S.sched.common.retainedCalJval
/-- `h_c`, `h_f`, `η`. -/
abbrev hC : ℝ := S.sched.hC
abbrev hF : ℝ := S.sched.hF
abbrev eta : ℝ := S.sched.eta
/-- `L_h`, `a_h`, `ε_h`, `E_h = √c_a ε_h / 𝔏₂`. -/
abbrev tol (h : ℝ) : ℝ := S.sched.tolerance h
abbrev prec (h : ℝ) : ℝ := S.sched.precision h
abbrev eps (h : ℝ) : ℝ := S.sched.epsilon h
abbrev E (h : ℝ) : ℝ := S.sched.retainedCalE h
/-- The anchor radius squared `R² = 𝔡₂`. -/
abbrev Rsq : ℝ := S.sched.common.d2

/-- `c_ρ`. -/
abbrev cρ : ℝ := S.A.cRho

/-- Nodal and validation estimate-error allowance `ε_n = ε_est = K_est E_h`. -/
def epsN (h : ℝ) : ℝ := S.A.Kest * S.E h

/-- The cache error of the starting test (`approxMomStart_gaussian_guarantee`): retained-probe offset plus
`slope · 3 κ L_h`, with `p = 𝔏₁`, exponent `1/32`, anchor radius `√𝔡₂`. -/
def Ec (h : ℝ) : ℝ :=
  Tests.approxMomProbeOffset (S.prec h) S.L1 (1 / 32) (Real.sqrt S.d2) S.X.cCov (S.tol h) S.X.κp +
    Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (3 * (S.X.κ * S.tol h))

/-- The mixed-time Jeffreys bound `j₀ = κ_mix ℓ_mix + e B_src + η_mix` with `ℓ_mix = 𝔏₂⁻¹`,
`η_mix = (4𝔏₂)⁻¹`, `p = 𝔏₁`, `c₀ = 1/32`, `C₀ = 1`, rate `1`, `D = 12𝔡₂`, `L_cov = 12 L_h`. -/
def j0 (h : ℝ) : ℝ :=
  S.X.κmix * (1 / S.L2) +
    Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) + 1 / (4 * S.L2)

end DirApproxSchedData

end SqrtDiffusion.Parameters
