import SqrtDiffusion.CurrentUpper.AdmissibleTube

/-! The current near-flow corollary on the whole source ball, with every
scalar gate discharged from the fixed calibration and admissibility. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion
open scoped ENNReal
variable {ι : Type} [Fintype ι]

structure PosteriorTubeControl (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (center : EuclideanSpace ℝ ι) (radius D lev C1 c1 : ℝ) : Prop where
  moment : ∀ y,‖y-center‖≤radius →
    Integrable (fun w => Real.exp (c1*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2))
      (SqrtDiffusion.Channel.posterior prior u y) ∧
    (∫ w,Real.exp (c1*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u y)≤Real.exp (C1*D)
  covariance : ∀ y,‖y-center‖≤radius →
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u y))≤C1*lev
  lipschitz : ∀ y y',‖y-center‖≤radius → ‖y'-center‖≤radius →
    ‖SqrtDiffusion.Channel.posteriorMean prior u y'-SqrtDiffusion.Channel.posteriorMean prior u y‖≤C1*lev*‖y'-y‖

/-- Literal cor:near at every regular point and every time of an admissible
step. No retained Picard event or pointwise tube hypothesis is added. -/
theorem near_regular_flow (S : SourcePredictorCalibration)
    (hphys : S.source.tuning.sigmaScale≤predictorPhysicalReserve S.source.tuning.analytic.amp)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z : EuclideanSpace ℝ (Fin d)) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    let Creg := sourceRegularityCoefficient S.source.tuning.analytic.amp
    let lev := 4*c.sigma/h
    h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev Creg z →
    (∀ τ∈Icc (0:ℝ) h,PosteriorTubeControl prior (s+τ)
      (exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ)
      (h*Real.sqrt (η*lev)) c.D lev (regularTubeConstant Creg) regularTubeExponent) ∧
      23*(regularTubeConstant Creg)*h*lev≤1/2 := by
  intro p c Creg lev hhi hz
  let T := S.source.tuning
  have hC : 2≤p.Cstar := by change 2≤S.Cstar; linarith only [S.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have hσc : c.sigma≤T.sigmaScale := by
    change T.sigmaScale/(p.ell d)≤T.sigmaScale
    exact div_le_self T.sigmaScale_pos.le g.confidence
  have hg := admissible_tube_margins T.analytic.amp_pos g.step hσc hphys g.dimension hη.le hh hhi
  refine ⟨?_,hg.2.2.2.2⟩
  intro τ hτ
  have ht := regular_flow_tube prior hDprior hm hh z hz g.dimension hg.2.2.1
    (sourceRegularityCoefficient_bounds T.analytic.amp_pos).1 hg.1 hg.2.1 hg.2.2.2.1 hτ
  exact ⟨fun y hy => ⟨(ht.1 y hy).1,(ht.1 y hy).2.1⟩,
    fun y hy => (ht.1 y hy).2.2,ht.2⟩

end SqrtDiffusion.CurrentUpper
