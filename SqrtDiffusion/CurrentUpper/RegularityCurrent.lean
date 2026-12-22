import SqrtDiffusion.CurrentUpper.PredictorCalibration

/-! The regularity exception bound at the same enlarged Creg used by the
literal current predictor and corrector. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

theorem regularity_exception_current (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hs : s≤-Real.log δ/2) (hh : 0<h) :
    let T:=S.source.tuning
    let p:=T.nativeTable.install S.Cstar ds ε δ η
    let c:=p.config d
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    let lev:=4*c.sigma/h
    (Channel.outputLaw prior s)
      ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*lev} \
        {z | RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev
          (sourceRegularityCoefficient T.analytic.amp) z})≤ENNReal.ofReal (2*Real.exp (-(p.ell d)/4)) := by
  intro T p c hlo hhi lev
  have H:=regularity_exception_source S.selector hd hds hdsd hε hε1 hδ hδ1 hη hη1 prior hIntr
    hDprior hmom hs hh hlo hhi
  have hC : 2≤p.Cstar:=by change 2≤S.Cstar; linarith only [S.confidence.large]
  have g:=p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have hl : 0≤lev:=div_nonneg (mul_nonneg (by norm_num) g.step.le) hh.le
  have hreg0 : 0≤regularityConstant S.selector:=(regularityConstant_pos S.selector).le
  have hreg : regularityConstant S.selector≤sourceRegularityCoefficient T.analytic.amp:=
    (sourceRegularityCoefficient_bounds T.analytic.amp_pos).2.1
  apply (measure_mono ?_).trans H
  intro z hz
  refine ⟨hz.1,?_⟩
  intro hold
  exact hz.2 (RegularPoint.mono_constant prior hDprior hmom hh (zero_le_one.trans g.confidence)
    (zero_le_one.trans g.dimension) hl hreg0 hreg z hold)

end SqrtDiffusion.CurrentUpper
