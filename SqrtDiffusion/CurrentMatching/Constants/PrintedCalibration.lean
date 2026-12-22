import SqrtDiffusion.CurrentMatching.Constants.PrintedTuning
import SqrtDiffusion.CurrentMatching.Constants.Simultaneous

/-! One final witness also retains the displayed precision comparison and
the Picard count for any absolute analytic prefactor fixed before inputs. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion

theorem CommonTuning.exists_finalCalibration_above (T : CommonTuning) (M : ℝ)
    (hM : 0≤M) (needed : ℝ) :
    ∃ S : FinalCalibration M, S.common.tuning=T ∧ needed≤S.common.Cstar := by
  have hσ := T.source.tuning.sigmaScale_pos
  have hA : 0≤T.gridCoefficient := by
    have hsite := T.siteCoefficient_pos
    unfold CommonTuning.gridCoefficient
    positivity
  have hF : 0≤T.fineCoefficient := by unfold CommonTuning.fineCoefficient; positivity
  obtain ⟨Cn,_,hCn⟩ := choose_numerical_confidence hA hF hM
  let target := max needed (max Cn (2*T.source.tuning.nativeTable.countReserve))
  obtain ⟨S,hST,hS⟩ := T.exists_calibration_above target
  have hNum : NumericalReserve S.tuning M S.Cstar := by
    rw [hST]
    exact hCn ((le_max_left Cn _).trans ((le_max_right _ _).trans hS))
  have hCount : 2*S.tuning.source.tuning.nativeTable.countReserve≤S.Cstar := by
    rw [hST]
    exact (le_max_right Cn _).trans ((le_max_right _ _).trans hS)
  exact ⟨⟨S,hCount,hNum⟩,hST,(le_max_left _ _).trans hS⟩

structure PrintedCalibration (C : ℝ) where
  final : FinalCalibration 4
  precision : 2*final.common.tuning.source.tuning.Cm*
    (final.common.tuning.source.tuning.Cr+1)^2≤final.common.tuning.source.tuning.ca⁻¹
  picardConfidence : 2*max 0 (Real.log C)≤final.common.Cstar

theorem exists_printedCalibration (C : ℝ) : Nonempty (PrintedCalibration C) := by
  obtain ⟨T,hT⟩ := exists_printed_commonTuning
  obtain ⟨S,hST,hC⟩ := T.exists_finalCalibration_above 4 (by norm_num) (2*max 0 (Real.log C))
  refine ⟨⟨S,?_,hC⟩⟩
  simpa only [hST] using hT

theorem PrintedCalibration.rows_precision {C : ℝ} (S : PrintedCalibration C)
    (d : ℕ) (ds ε δ : ℝ) {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    let c := S.final.common.config d ds ε δ η
    η*(c.m:ℝ)≤2*S.final.common.tuning.source.tuning.Cm*
      (S.final.common.tuning.source.tuning.Cr+1)^2 ∧
      2*S.final.common.tuning.source.tuning.Cm*
        (S.final.common.tuning.source.tuning.Cr+1)^2≤c.Ca := by
  intro c
  exact ⟨eta_rounded_rows S.final.common.tuning.source.tuning.hCr.le
    S.final.common.mesh_large.1 hη hη1,S.precision⟩

open MeasureTheory
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem PrintedCalibration.picard_count {C : ℝ} (S : PrintedCalibration C) (hC : 0<C)
    (P : SourceSiteProblem S.final.common.source.source d prior) :
    Real.logb 2 (C*Real.sqrt P.config.D)≤
      (Nat.ceil (SqrtDiffusion.NovemberGridPadding.SinglePath.paperFixedPicard*P.parameters.ell d):ℝ) := by
  have hL := (P.parameters.literal_log_geometry P.hd P.heta P.heta_one
    P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one).1
  have hLarge : 0≤P.parameters.Cstar := by
    have H := S.final.common.confidence.large
    change 64≤P.parameters.Cstar at H
    linarith only [H]
  have H := mul_le_mul_of_nonneg_left hL hLarge
  have hLog : Real.log C≤P.parameters.ell d := by
    have HC := S.picardConfidence
    have hm := le_max_right 0 (Real.log C)
    change P.parameters.Cstar*(1/2)≤P.parameters.ell d at H
    change 2*max 0 (Real.log C)≤P.parameters.Cstar at HC
    linarith only [H,HC,hm]
  exact picard_ceil_ge_log_sqrt P.gridSetup.dimension P.gridSetup.confidence hC P.ledgerSizes.bankLog hLog

end SqrtDiffusion.CurrentMatching.Constants
