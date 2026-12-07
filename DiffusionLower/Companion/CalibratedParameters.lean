import DiffusionLower.Companion.Calibration
import DiffusionLower.Companion.InputBridge
import SqrtDiffusion.Algorithm.V3HeadlineKL

/-!
# Absolute headline choices and the literal calibrated public parameters

The absolute table and constants are chosen before any public problem data or
unknown input. All subsequent choices use only public numerical parameters.
This module transfers the proved scalar calibration to the original headline
expressions; it does not assume or construct an Algorithm witness.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Companion.CalibratedParameters
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.V3Headline SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3KL

/-- The absolute table selected once from the proved headline. -/
def table : EarlyChoiceV3B := Classical.choose thm_kl_exists
/-- Absolute coefficient selected before any problem parameters. -/
def riskConstant : ℝ := Classical.choose (Classical.choose_spec thm_kl_exists)
def bExp : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec thm_kl_exists))
def countExp : ℕ := Classical.choose (Classical.choose_spec
  (Classical.choose_spec (Classical.choose_spec thm_kl_exists)))

/-- The original complete headline guarantee, for these fixed choices. -/
theorem headlineSpec :
    bExp = table.bexp ∧ 0 < riskConstant ∧ 0 < bExp ∧ 0 < countExp ∧
      1 ≤ table.CB ∧ 1 ≤ klCH table ∧
      ∀ (data : ProblemData) (sched : ReferenceSchedule table.c data)
        (prior : Measure (Pt (table.S data sched))) [IsProbabilityMeasure prior]
        (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
        (score : ℝ → Pt (table.S data sched) → Pt (table.S data sched)) (hscore : Measurable (Function.uncurry score))
        (εsc : ℝ) (hεsc : 0 ≤ εsc)
        (_hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
        (_hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
        (epsbar : ℝ) (hεle : εsc ≤ epsbar)
        (hsmall : klCH table * (data.xi ^ 2 + (table.CB * Real.sqrt (data.dstar / sched.n0) * L0 data ^ table.bexp) ^ 2 *
          epsbar ^ 2) ≤ 1 / 4),
        IsProbabilityMeasure (klRunOf table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall) ∧
        klDiv (piDelta table data sched prior)
            (V3KL.output (klRunOf table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall)) ≤
          ENNReal.ofReal (riskConstant * L0 data * (data.xi ^ 2 + data.dstar / sched.n0 * L0 data ^ (2 * bExp) * epsbar ^ 2)) ∧
        expectedCount (klRunOf table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall) ≤
          ENNReal.ofReal (riskConstant * sched.n0 * L0 data ^ countExp) ∧
        CountLE (klRunOf table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall)
          (riskConstant * data.dstar * L0 data ^ countExp) ∧
        (∀ᵐ x ∂(klAdaptiveLaw table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall),
          ∀ ω : ℕ → (corrCP (T := table.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω,
            ((execCalls score (klCap table data sched εsc epsbar hεsc hεle hsmall)
              (corrCP (T := table.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) (rr x) ω
              (nMax (table.S data sched)) : ℕ) : ℝ) ≤ riskConstant * data.dstar * L0 data ^ countExp) ∧
        CountLE (klAuxOf table data sched score hscore εsc epsbar hεsc hεle hsmall) (riskConstant * data.dstar * L0 data ^ countExp) ∧
        (∀ μ : Measure (RecHist (table.S data sched) (nMax (table.S data sched)) ×
            (ℕ → (corrCP (T := table.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω)),
          μ.map Prod.fst = klAdaptiveLaw table data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall →
          ENNReal.ofReal (1 - klTheta table data sched εsc epsbar hεsc hεle hsmall) *
              ∫⁻ p, (execCalls score (klCap table data sched εsc epsbar hεsc hεle hsmall)
                (corrCP (T := table.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) (rr p.1) p.2
                (nMax (table.S data sched)) : ℝ≥0∞) ∂μ +
            ENNReal.ofReal (klTheta table data sched εsc epsbar hεsc hεle hsmall) *
              expectedCount (klAuxOf table data sched score hscore εsc epsbar hεsc hεle hsmall) ≤
          ENNReal.ofReal (riskConstant * sched.n0 * L0 data ^ countExp)) :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec thm_kl_exists)))

theorem bExp_eq : bExp = table.bexp := headlineSpec.1
theorem riskConstant_pos : 0 < riskConstant := headlineSpec.2.1
theorem bExp_pos : 0 < bExp := headlineSpec.2.2.1
theorem countExp_pos : 0 < countExp := headlineSpec.2.2.2.1
theorem table_CB_ge_one : 1 ≤ table.CB := headlineSpec.2.2.2.2.1
theorem table_CH_ge_one : 1 ≤ klCH table := headlineSpec.2.2.2.2.2.1

def envelope : ℝ := Calibration.envelope riskConstant (klCH table) table.CB
def exponent : ℝ := Calibration.exponent (bExp : ℝ)
def cup : ℝ := Calibration.cup envelope (bExp : ℝ)
def upperConstant : ℝ := riskConstant * (Calibration.logFactor envelope) ^ (countExp : ℝ)

theorem envelope_ge_one : 1 ≤ envelope := Calibration.envelope_ge_one _ _ _
theorem exponent_gt_half : 1 / 2 < exponent := by
  have hb : 0 < (bExp : ℝ) := by exact_mod_cast bExp_pos
  unfold exponent Calibration.exponent
  linarith
 theorem cup_pos : 0 < cup := Calibration.cup_pos envelope_ge_one
 theorem cup_le_one : cup ≤ 1 := Calibration.cup_le_one envelope_ge_one (by exact_mod_cast bExp_pos)
 theorem upperConstant_pos : 0 < upperConstant := by
  have hK : 0 < Calibration.logFactor envelope := by linarith [Calibration.logFactor_ge_one envelope_ge_one]
  exact mul_pos riskConstant_pos (Real.rpow_pos_of_pos hK _)

/-- Headline L0 is bounded by the literal lower-model accuracy logarithm. -/
theorem L0_le_accuracyLog (data : ProblemData) :
    V3Headline.L0 data ≤ TradeoffLower.accuracyLog data.d data.delta data.xi := by
  have hd : 0 < (data.d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) data.two_le_d)
  have hp : 0 < Real.sqrt data.delta * data.xi := mul_pos (Real.sqrt_pos.2 data.delta_pos) data.xi_pos
  have hlog := Real.log_le_log (div_pos hd hp)
    (show (data.d : ℝ) / (Real.sqrt data.delta * data.xi) ≤
      2 * data.d / (Real.sqrt data.delta * data.xi) by apply div_le_div_of_nonneg_right _ hp.le; linarith)
  unfold TradeoffLower.accuracyLog V3Headline.L0
  linarith

/-- Public ProblemData, with xi calibrated from the original accuracy logarithm. -/
def calibratedData (d : ℕ) (D delta eps : ℝ) (hD : 2 ≤ D) (hDd : D ≤ d)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) : ProblemData :=
  problemData d D delta (Calibration.calibratedXi envelope (TradeoffLower.accuracyLog d delta eps) eps)
    (by have : (2 : ℝ) ≤ d := hD.trans hDd; exact_mod_cast this)
    (by linarith) hDd hdelta hdelta1
    (Calibration.calibrated_parameters envelope_ge_one hD hDd hdelta hdelta1 heps heps1).1
    (Calibration.calibrated_parameters envelope_ge_one hD hDd hdelta hdelta1 heps heps1).2.1

/-- All gates use advertised public scalars; the unknown input is absent. -/
def calibratedSchedule (d : ℕ) (D delta eps : ℝ) (hD : 2 ≤ D) (hDd : D ≤ d)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (heps : 0 < eps) (heps1 : eps ≤ 1 / 16)
    (n : ℝ) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D) :
    ReferenceSchedule table.c (calibratedData d D delta eps hD hDd hdelta hdelta1 heps heps1) :=
  referenceSchedule table.c _ n hn hnD

/-- Scalar calibration expressed in the literal headline's L0 and natural powers. -/
theorem calibrated_bounds (d : ℕ) (D delta eps esc n : ℝ)
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hesc : 0 ≤ esc)
    (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hscore : esc ≤ cup * eps * Real.sqrt (n / D) / (TradeoffLower.accuracyLog d delta eps) ^ exponent) :
    let data := calibratedData d D delta eps hD hDd hdelta hdelta1 heps heps1
    let sched := calibratedSchedule d D delta eps hD hDd hdelta hdelta1 heps heps1 n hn hnD
    0 < V3Headline.L0 data ∧
      V3Headline.L0 data ≤ TradeoffLower.accuracyLog d delta data.xi ∧
      riskConstant * V3Headline.L0 data * (data.xi ^ 2 + data.dstar / sched.n0 *
        V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2) ≤ eps ^ 2 ∧
      klCH table * (data.xi ^ 2 + (table.CB * Real.sqrt (data.dstar / sched.n0) *
        V3Headline.L0 data ^ table.bexp) ^ 2 * esc ^ 2) ≤ 1 / 4 ∧
      riskConstant * sched.n0 * V3Headline.L0 data ^ countExp ≤
        upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ) := by
  let data := calibratedData d D delta eps hD hDd hdelta hdelta1 heps heps1
  let sched := calibratedSchedule d D delta eps hD hDd hdelta hdelta1 heps heps1 n hn hnD
  let Lxi := TradeoffLower.accuracyLog d delta data.xi
  have hCH : 0 < klCH table := by linarith [table_CH_ge_one]
  have hb : 0 < (bExp : ℝ) := by exact_mod_cast bExp_pos
  have hc : 0 < (countExp : ℝ) := by exact_mod_cast countExp_pos
  have hcal := Calibration.source_calibration (Cr := riskConstant) (CH := klCH table) (CB := table.CB)
    hCH hb hc hD hDd hdelta hdelta1 heps heps1 hesc hn hnD hscore
  change 0 < data.xi ∧ data.xi < 1 / 4 ∧
    riskConstant * Lxi * (data.xi ^ 2 + D / n * Lxi ^ (2 * (bExp : ℝ)) * esc ^ 2) ≤ eps ^ 2 ∧
    klCH table * (data.xi ^ 2 + (table.CB * Real.sqrt (D / n) * Lxi ^ (bExp : ℝ)) ^ 2 * esc ^ 2) ≤ 1 / 4 ∧
    n * Lxi ^ (countExp : ℝ) ≤ (Calibration.logFactor envelope) ^ (countExp : ℝ) * n *
      (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ) at hcal
  have hL0 : 0 < V3Headline.L0 data := (V3Headline.one_lt_L0 sched).trans' (by norm_num)
  have hlog : V3Headline.L0 data ≤ Lxi := L0_le_accuracyLog data
  have hn0 : 0 < n := (Real.sqrt_pos.2 (by linarith : 0 < D)).trans_le hn
  have hdn : 0 ≤ D / n := div_nonneg (by linarith) hn0.le
  have hp (k : ℕ) : V3Headline.L0 data ^ k ≤ Lxi ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hL0.le hlog k
  have hpn (k : ℕ) : 0 ≤ V3Headline.L0 data ^ k := pow_nonneg hL0.le k
  have hpow : V3Headline.L0 data ^ (2 * table.bexp) ≤ Lxi ^ (2 * (bExp : ℝ)) := by
    convert hp (2 * bExp) using 1 <;> simp only [bExp_eq, Nat.cast_mul, Nat.cast_ofNat]
  have hinner : data.xi ^ 2 + D / n * V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2 ≤
      data.xi ^ 2 + D / n * Lxi ^ (2 * (bExp : ℝ)) * esc ^ 2 := by
    gcongr
  have hinner0 : 0 ≤ data.xi ^ 2 + D / n * V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2 := by positivity
  have hrisk : riskConstant * V3Headline.L0 data * (data.xi ^ 2 + D / n *
      V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2) ≤ eps ^ 2 := by
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hlog riskConstant_pos.le) hinner hinner0
      (mul_nonneg riskConstant_pos.le (hL0.le.trans hlog))) hcal.2.2.1
  have hCB0 : 0 ≤ table.CB := (by norm_num : (0 : ℝ) ≤ 1).trans table_CB_ge_one
  have hxi0 := data.xi_pos.le
  have hbase : table.CB * Real.sqrt (D / n) * V3Headline.L0 data ^ table.bexp ≤
      table.CB * Real.sqrt (D / n) * Lxi ^ (bExp : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · simpa only [bExp_eq] using hp bExp
    · positivity
  have hbase0 : 0 ≤ table.CB * Real.sqrt (D / n) * V3Headline.L0 data ^ table.bexp := by
    have := table_CB_ge_one
    positivity
  have hsmall : klCH table * (data.xi ^ 2 +
      (table.CB * Real.sqrt (D / n) * V3Headline.L0 data ^ table.bexp) ^ 2 * esc ^ 2) ≤ 1 / 4 := by
    apply le_trans ?_ hcal.2.2.2.1
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase 2) (sq_nonneg esc))) hCH.le
  have hcount : riskConstant * n * V3Headline.L0 data ^ countExp ≤
      upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ) := by
    calc
      _ ≤ riskConstant * (n * Lxi ^ (countExp : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp countExp) hn0.le) riskConstant_pos.le
      _ ≤ riskConstant * ((Calibration.logFactor envelope) ^ (countExp : ℝ) * n *
          (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ)) :=
        mul_le_mul_of_nonneg_left hcal.2.2.2.2 riskConstant_pos.le
      _ = _ := by unfold upperConstant; ring
  exact ⟨hL0, hlog, hrisk, hsmall, hcount⟩

end DiffusionLower.Companion.CalibratedParameters
