import SqrtDiffusion.CurrentUpper.PredictorCalibration
import SqrtDiffusion.Algorithm.DigestionPersistenceMargins

/-! Deterministic-time covariance persistence with all numerical size gates
supplied by the same fixed source calibration. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.November
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

/-- The source covariance amplification constant and exceptional coefficient. -/
def sourcePersistenceConstant : ℝ := 4000000/16

def sourcePersistenceFailure (ell : ℝ) : ℝ := (2+6*(Real.exp 1+1))*Real.exp (-(4*ell))

set_option maxHeartbeats 1400000 in
theorem source_persistence_calibrated (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior a b hf hc : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hab : a≤b) (hend : b≤-Real.log δ/2) (hhf : 0<hf) (hhc : 0<hc) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    c.sigma/(2*c.D)≤hf → hc≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    TwoTimePersistence (analyticPanelBase prior hab) (visitCovariance prior hDprior hm hη.le hab)
      a b hf hc c.sigma sourcePersistenceConstant (sourcePersistenceFailure (p.ell d)) := by
  intro p c hlo hhi
  let T := S.source.tuning
  have hσ : 0<p.cSigma := T.sigmaScale_pos
  have hσhalf : p.cSigma≤1/2 := T.sigmaScale_le_half
  have hC : 2≤p.Cstar := by change 2≤S.Cstar; linarith only [S.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 hσ hσhalf hC
  have hsp : 2≤paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hsp0 : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hpic : 0≤paperFixedPicard := by norm_num [paperFixedPicard]
  have sizes := p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1 hσ hσhalf
    T.hCJ.le T.hCr.le T.hCm.le (by norm_num : (1:ℝ)≤1) hsp hpic S.confidence.retained
  obtain ⟨hL,_,_,_,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have hDlog : Real.log c.D≤S.Cstar*p.baseLog d := sizes.bankLog
  have hConf := (S.confidence.actual_margins hL g.dimension hDlog (by norm_num : (1:ℝ)≤1) hsp0).2.2.2
  have hTiny : 16*(1:ℝ)^2*p.cSigma≤(1/16200000:ℝ)^2 := by
    have ht := S.persistenceSmall
    change 16*p.cSigma≤(1/16200000:ℝ)^2 at ht
    simpa only [one_pow,mul_one] using ht
  have hIntr' : Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support≤ds := by
    simpa only [Fintype.card_fin] using hIntr
  have H := analyticPanel_digest_persistence prior hDprior hm ⟨hη,hη1⟩ hab hδ hend hIntr'
    g.confidence (by linarith only [hds] : 0≤ds) hσ (by norm_num : (1:ℝ)≤1) hhf hhc
    hTiny hConf hlo hhi
  change TwoTimePersistence _ _ a b hf hc (p.cSigma/p.ell d) sourcePersistenceConstant _
  simpa only [sourcePersistenceConstant,sourcePersistenceFailure,mul_one,one_mul] using H

end SqrtDiffusion.CurrentUpper
