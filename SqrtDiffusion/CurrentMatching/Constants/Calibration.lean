import SqrtDiffusion.CurrentUpper.DriftCalibration
import SqrtDiffusion.CurrentUpper.SourceCoefficientCongruence
import SqrtDiffusion.CurrentMatching.Picard.Calibrated

/-! A single physical tuning is chosen before the final confidence multiplier.
Only the analytic step is shrunk; the moment, mesh and precision constants are
retained. All choices precede the dimension, prior, errors and score field. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath

structure CommonTuning where
  source : SourcePredictorTuning
  bankSmallA : 4*source.tuning.sigmaScale≤nativeBankSmallA
  bankSmallB : 4*source.tuning.sigmaScale≤nativeBankSmallB
  persistenceSmall : 16*source.tuning.sigmaScale≤(1/16200000:ℝ)^2
  drift : source.tuning.sigmaScale≤sourceDriftReserve source.tuning.ca source.tuning.analytic.amp
  picard : source.tuning.sigmaScale≤Picard.sourceSigmaReserve source.tuning.analytic.amp
  corrector : source.tuning.sigmaScale≤1/(2048*256^2)

/-- Install every physical reserve before selecting confidence. -/
theorem exists_commonTuning : Nonempty CommonTuning := by
  obtain ⟨S⟩ := exists_sourceDriftCalibration
  let T := S.source.source.source
  let room := min (Picard.sourceSigmaReserve T.tuning.analytic.amp) (1/(2048*256^2):ℝ)
  have hroom : 0<room := lt_min (Picard.sourceSigmaReserve_pos T.tuning.analytic.amp_pos)
    (by norm_num)
  let step := min T.tuning.analytic.step (4*room/paperFixedSpacing)
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hs : 0<step := lt_min T.tuning.analytic.step_pos (by positivity)
  let Q := shrinkSourcePredictorTuning T hs (min_le_left _ _)
  have hQT : Q.tuning.sigmaScale≤T.tuning.sigmaScale := by
    change paperFixedSpacing*step/4≤paperFixedSpacing*T.tuning.analytic.step/4
    gcongr
    exact min_le_left _ _
  have hQ : Q.tuning.sigmaScale≤room := by
    have H := (le_div_iff₀ hsp).mp
      (min_le_right T.tuning.analytic.step (4*room/paperFixedSpacing))
    change paperFixedSpacing*step/4≤room
    nlinarith only [H]
  refine ⟨⟨Q,?_,?_,?_,?_,hQ.trans (min_le_left _ _),hQ.trans (min_le_right _ _)⟩⟩
  · exact (mul_le_mul_of_nonneg_left hQT (by norm_num)).trans S.source.source.bankSmallA
  · exact (mul_le_mul_of_nonneg_left hQT (by norm_num)).trans S.source.source.bankSmallB
  · exact (mul_le_mul_of_nonneg_left hQT (by norm_num)).trans S.source.source.persistenceSmall
  · exact hQT.trans S.reserve

/-- Repackage a fixed tuning with a later confidence choice. -/
def CommonTuning.calibration (T : CommonTuning) (C : ℝ)
    (hC : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing C) :
    SourceDriftCalibration :=
  ⟨⟨⟨T.source,T.bankSmallA,T.bankSmallB,T.persistenceSmall,C,hC⟩,
      T.drift.trans (min_le_left _ _)⟩,T.drift⟩

/-- The exact sharp union coefficient is a function of the tuning alone. -/
def CommonTuning.siteCoefficient (T : CommonTuning) : ℝ :=
  let t := T.source.tuning
  let n := paperPredictorCubic t.CJ t.Cr t.Cm+1
  max (3+(6+2048*((1:ℝ)+1))+sourceNodesConstant*n*48^3)
    (nativeBankFactor 17 t.sigmaScale+sourceNodesConstant*n/(2*t.sigmaScale))

theorem CommonTuning.siteCoefficient_eq (T : CommonTuning) (C : ℝ)
    (hC : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing C) :
    sourceSiteCoefficient (T.calibration C hC).source=T.siteCoefficient := rfl

theorem CommonTuning.confidence_preserves_tuning (T : CommonTuning) (C D : ℝ)
    (hC : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing C)
    (hD : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing D) :
    (T.calibration C hC).source.source.source.tuning=
      (T.calibration D hD).source.source.source.tuning := rfl

theorem CommonTuning.confidence_preserves_coefficient (T : CommonTuning) (C D : ℝ)
    (hC : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing C)
    (hD : T.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing D) :
    sourceSiteCoefficient (T.calibration C hC).source=
      sourceSiteCoefficient (T.calibration D hD).source := rfl

structure CommonCalibration where
  tuning : CommonTuning
  Cstar : ℝ
  confidence : tuning.source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing Cstar
  scoreMargin : 576*tuning.siteCoefficient≤Cstar

def CommonCalibration.source (S : CommonCalibration) : SourceDriftCalibration :=
  S.tuning.calibration S.Cstar S.confidence

/-- The confidence can exceed any further absolute numerical requirement while
the physical tuning and its sharp score coefficient remain fixed. -/
theorem CommonTuning.exists_calibration_above (T : CommonTuning) (needed : ℝ) :
    ∃ S : CommonCalibration, S.tuning=T ∧ needed≤S.Cstar := by
  obtain ⟨C,hN,hA,hC⟩ := T.source.tuning.nativeTable.choose_absolute_confidence
    17 1 paperFixedSpacing needed (576*T.siteCoefficient)
  exact ⟨⟨T,C,hC,hA⟩,rfl,hN⟩

/-- A common installed table exists before all problem inputs, with arbitrary
additional absolute confidence and the sharp score reserve. -/
theorem exists_commonCalibration_above (needed : ℝ) :
    ∃ S : CommonCalibration, needed≤S.Cstar := by
  obtain ⟨T⟩ := exists_commonTuning
  obtain ⟨S,_,hS⟩ := T.exists_calibration_above needed
  exact ⟨S,hS⟩

theorem CommonCalibration.picard (S : CommonCalibration) :
    S.source.source.source.source.tuning.sigmaScale≤
      Picard.sourceSigmaReserve S.source.source.source.source.tuning.analytic.amp := S.tuning.picard

theorem CommonCalibration.corrector (S : CommonCalibration) :
    S.source.source.source.source.tuning.sigmaScale≤1/(2048*256^2) := S.tuning.corrector

theorem CommonCalibration.score_margin (S : CommonCalibration) :
    576*sourceSiteCoefficient S.source.source≤S.Cstar := S.scoreMargin

end SqrtDiffusion.CurrentMatching.Constants
