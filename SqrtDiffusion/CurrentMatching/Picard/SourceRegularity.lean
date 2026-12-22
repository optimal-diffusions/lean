import SqrtDiffusion.CurrentMatching.Picard.RetentionConfidence

/-! Literal source regularity probability through the actual larger-p
retained set. This is separate from the earlier alternative regularity proof. -/
noncomputable section
open Real MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

set_option maxHeartbeats 1600000 in
theorem regularity_exception_same_exponent (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hs : s≤-log δ/2) (hh : 0<h) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    let L:=4*c.sigma/h
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    (SqrtDiffusion.Channel.outputLaw prior s)
      ({z | sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\
        {z | RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D L
          (sourceRegularityCoefficient cal.pre.tuning.analytic.amp) z})≤
        ENNReal.ofReal (2*exp (-(p.ell d)/4)) := by
  intro p c L hLower hUpper
  let pp:=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d)
  let κ:=paperFixedSpacing*p.ell d
  let τ:=min h (1/(pp*c.D))
  let R:=picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
    (Nat.ceil (paperFixedPicard*p.ell d)+1)
  have hReg:=calibrated_retained_regular cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve prior (s:=s)
    hDprior hm hh hLower hUpper
  have hEx:=calibrated_retained_exclusion_small cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve prior
    hIntr hDprior hm hs hh hLower hUpper
  have hSub : {z | sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\
      {z | RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D L
        (sourceRegularityCoefficient cal.pre.tuning.analytic.amp) z}⊆
      {z | sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\R := by
    intro z hz
    exact ⟨hz.1,fun hr => hz.2 (hReg z hr)⟩
  apply (measure_mono hSub).trans (hEx.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hell:=installed_confidence_large cal hd hε hε1 hδ hδ1 hη hη1 (ds:=ds)
  have H : exp (-(p.ell d)/2)≤exp (-(p.ell d)/4) := exp_le_exp.2 (by linarith)
  nlinarith [exp_pos (-(p.ell d)/4)]

end SqrtDiffusion.CurrentMatching.Picard
