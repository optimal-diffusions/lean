import SqrtDiffusion.CurrentUpper.DriftGeneral
import SqrtDiffusion.CurrentUpper.DriftMarginal

/-! The literal source drift comparison, stated directly under the actual
filtered reference process marginal rather than a surrogate Gaussian norm. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_general_drift_actual_marginal (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ eta : ℝ} (hds : 1≤ds) (hε : 0<ε) (hε1 : ε≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d))
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (hzero : curve 0=z) :
    let p:=sourceProblemParameters S.source ds ε δ eta
    let c:=p.config d
    let lev:=4*c.sigma/h
    let eps:=Real.sqrt (eta*lev)
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (eta*c.D) →
    RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev
      (sourceRegularityCoefficient S.source.source.source.tuning.analytic.amp) z →
    (∀ u∈Icc (0:ℝ) h,‖curve u-exactElapsed prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z u‖≤h*eps) →
    (∀ u∈Icc (0:ℝ) h,‖Channel.posteriorMean prior (s+u) (curve u)-Real.exp u • cache‖≤3*Real.sqrt lev) →
    (∀ᵐ u : ℝ,u∈Icc (0:ℝ) h →
      ‖intervalACDerivative h curve u-Channel.posteriorMean prior (s+u) (curve u)‖≤eps) →
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d),∃ hi : Integrable v volume,
      Measurable v ∧ v=ᵐ[volume] intervalACDerivative h curve ∧
      IsWeakAdditiveSolution hh.le eta z (fun t y => boundedGuideForce eta cache v t-eta • y)
        (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
        Prod.snd (affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi)) ∧
      (∀ t : Icc (0:ℝ) h,
        ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
          (fun w => affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi) w t)=
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
            (referenceTilt eta t.val) (curve (lag eta t.val)) (Real.exp (lag eta t.val) • cache) g)) ∧
      ∀ᵐ tau : ℝ,∀ ht : tau∈Ioc (0:ℝ) h,
        let t : Icc (0:ℝ) h:=⟨tau,ht.1.le,ht.2⟩
        let ν:=((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
          (fun w => affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi) w t)
        let f:=fun y => (1+eta) • Channel.posteriorMean prior (s+tau) y-boundedGuideForce eta cache v tau
        MemLp f (ENNReal.ofReal (p.ell d)) ν ∧ lpNorm f (ENNReal.ofReal (p.ell d)) ν≤(256:ℝ)*eps/16 := by
  intro p c lev eps hlo hhi hz hpos hmean hdefect
  obtain ⟨v,hvi,hvm,hve,hweak,hquery,hmoment⟩:=source_general_drift S hd hds hε hε1 hδ hδ1
    heta heta1 prior hDprior hm hh z cache curve hAC hzero hlo hhi hz hpos hmean hdefect
  refine ⟨v,hvi,hvm,hve,hweak,hquery,?_⟩
  filter_upwards [hmoment] with tau ht htI
  let t : Icc (0:ℝ) h:=⟨tau,htI.1.le,htI.2⟩
  exact residual_marginal_of_query_law prior s eta tau (p.ell d) ((256:ℝ)*eps/16)
    (curve (lag eta tau)) cache (v (lag eta tau)) _ (hquery t) (ht htI).1 (ht htI).2

end SqrtDiffusion.CurrentUpper
