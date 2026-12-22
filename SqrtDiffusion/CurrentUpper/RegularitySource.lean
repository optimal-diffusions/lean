import SqrtDiffusion.CurrentUpper.RegularityProbability

/-! Exact source constant Cstart=max(1,Cg/(4cg))=128 for Cg=16,cg=1/32.
The upstream stronger covariance-gate theorem is preserved unchanged. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

/-- The exact source starting constant at the proved posterior-good constants. -/
theorem source_starting_constant : max (1:ℝ) (16/(4*(1/32))) = 128 := by norm_num

/-- Current `lem:regularity` with its literal Cstart=128 covariance gate. -/
theorem regularity_exception_source (cal : SelectorCalibration) {d : ℕ}
    (hd : 1 ≤ d) {ds ε δ η : ℝ} (hds : 1 ≤ ds) (hdsd : ds ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension d δ prior.support ≤ ds)
    {Dprior : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    {s h : ℝ} (hs : s ≤ -Real.log δ/2) (hh : 0 < h) :
    let p := cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c := p.config d
    c.sigma/(2*c.D) ≤ h → h ≤ c.sigma/max (Real.sqrt c.D) (η*c.D) →
    let lev := 4*c.sigma/h
    (SqrtDiffusion.Channel.outputLaw prior s)
      ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 128*lev} \
        {z | RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev (regularityConstant cal) z}) ≤
      ENNReal.ofReal (2*Real.exp (-(p.ell d)/4)) := by
  intro p c hlo hhi lev
  have hprob := regularity_exception_calibrated cal hd hds hdsd hε hε1 hδ hδ1 hη hη1
    prior hIntr hDprior hm hs hh hlo hhi
  apply (measure_mono ?_).trans hprob
  intro z hz
  refine ⟨?_,hz.2⟩
  have hlev : 0 ≤ lev := by
    dsimp [lev]
    have hsigma := cal.pre.tuning.sigmaScale_pos
    change 0 ≤ 4*(cal.pre.tuning.sigmaScale/p.ell d)/h
    have hC : 2 ≤ p.Cstar := by change 2 ≤ cal.Cstar; linarith only [cal.confidence.large]
    have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 cal.pre.tuning.sigmaScale_pos
      cal.pre.tuning.sigmaScale_le_half hC
    exact div_nonneg (mul_nonneg (by norm_num) g.step.le) hh.le
  exact hz.1.trans (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 32*(16+1)) hlev)

/-- Source-good starts automatically pass the literal Cstart=128 gate on
any finest step whose covariance level is at least 4D. -/
theorem source_good_finest_covariance
    {ι : Type} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (z : EuclideanSpace ℝ ι) {D lev : ℝ}
    (hgood : SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp (16*D))
    (hlev : 4*D ≤ lev) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 128*lev := by
  have hF := startingFrobenius_le_trace prior s z
  rw [posteriorTrace_eq_centered_secondMoment,SqrtDiffusion.Channel.integral_posteriorFluctuation_norm_sq] at hF
  have ht := posterior_trace_at_good_point prior (u:=s) z hgood
  exact (hF.trans ht).trans (by linarith only [hlev])

/-- Any accepted non-fine covariance test already passes the source
Cstart=128 gate. The comparison level of its bank is no larger than the
chosen level, as the chosen step is no longer than the available maximum. -/
theorem source_selector_covariance_gate {F estimate level bankLevel : ℝ}
    (hlevel : 0 ≤ level) (hbank : bankLevel ≤ level)
    (hlower : (3/4:ℝ)*F-bankLevel/32 ≤ estimate) (hpass : estimate ≤ level/4) :
    F ≤ 128*level := by linarith

end SqrtDiffusion.CurrentUpper
