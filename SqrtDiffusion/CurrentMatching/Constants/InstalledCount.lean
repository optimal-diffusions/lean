import SqrtDiffusion.CurrentMatching.Constants.FinalCalibration
import SqrtDiffusion.CurrentUpper.Count.TraceBudget

/-! The common late confidence pays for the literal source sampler's
deterministic half ceiling, using its actual count and cap. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Algorithm.Execution ScoreProgram

theorem FinalCalibration.rawBudget_half {M : ℝ} (S : FinalCalibration M) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) :
    let p := S.common.parameters ds ε δ η
    (p.rawBudget d:ℝ)≤(1/2:ℝ)*(p.ell d)^6*(Real.sqrt ds+η*ds) := by
  intro p
  exact Count.deterministic_source_budget_half p hd hds hdsd hη hη1 hδ hδ1 hε hε1
    S.common.tuning.source.tuning.sigmaScale_pos S.common.tuning.source.tuning.sigmaScale_le_half
    S.common.tuning.source.tuning.hCJ.le S.common.tuning.source.tuning.hCr.le
    S.common.tuning.source.tuning.hCm.le (by norm_num [p,CommonCalibration.parameters,
      sourceProblemParameters,CommonCalibration.source,CommonTuning.calibration,
      LocalTuning.nativeTable,FixedTableConstants.install])
    (by norm_num [p,CommonCalibration.parameters,sourceProblemParameters,CommonCalibration.source,
      CommonTuning.calibration,LocalTuning.nativeTable,FixedTableConstants.install,nativeCapCoefficient])
    (by norm_num [p,CommonCalibration.parameters,sourceProblemParameters,CommonCalibration.source,
      CommonTuning.calibration,LocalTuning.nativeTable,FixedTableConstants.install,nativeOccupationCoefficient])
    S.common.confidence.large S.countMargin

theorem FinalCalibration.native_trace_half {M : ℝ} (S : FinalCalibration M) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) :
    let p := S.common.parameters ds ε δ η
    ∀ (hab : (p.config d).a<(p.config d).b) (hN : 0<p.gridCount d)
      (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
      (w : (p.config d).NativeTape d (p.gridCount d) (p.scaleCount d) (p.selectorCount d))
      {y : EuclideanSpace ℝ (Fin d)} {tr : List (ScoreEvent (Fin d))},
      Replies ((sourceNativeSampler (p.config d) d (p.gridCount d) (p.scaleCount d)
        (p.selectorCount d) hab hN hm hr).program w) y tr →
      (tr.length:ℝ)≤(1/2:ℝ)*(p.ell d)^6*(Real.sqrt ds+η*ds) := by
  intro p hab hN hm hr w y tr ht
  exact (Nat.cast_le.mpr (Count.source_native_trace_rawBudget p hab hN hm hr w ht)).trans
    (S.rawBudget_half hd hds hdsd hε hε1 hδ hδ1 hη hη1)

end SqrtDiffusion.CurrentMatching.Constants
