import SqrtDiffusion.CurrentUpper.DriftGeneralLaw
import SqrtDiffusion.CurrentUpper.GuideCongruence

/-! The complete source drift witness also retains its global Borel velocity
bound and exact primitive, needed for clipped-reference local boundedness. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_general_drift_bounded (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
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
      (∀ t,‖v t‖≤eps+3*Real.sqrt lev+Real.exp h*‖cache‖) ∧
      (∀ t∈Icc (0:ℝ) h,curve t=z+∫ u in (0:ℝ)..t,v u) ∧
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
  let mean:=fun u => Channel.posteriorMean prior (s+u) (curve u)
  let M:=eps+3*Real.sqrt lev+Real.exp h*‖cache‖
  have hM : 0≤M:=by dsimp [M,eps]; positivity
  obtain ⟨v,hvm,hvi,hvb,hve,hrep,_⟩:=exists_bounded_guide_derivative hh.le hM curve hAC
    (ac_guide_derivative_bound curve mean cache hmean hdefect)
  obtain ⟨v',hvi',hvm',hve',hweak,hquery,hmoment⟩:=source_general_drift_actual_marginal S hd hds hε hε1 hδ hδ1
    heta heta1 prior hDprior hm hh z cache curve hAC hzero hlo hhi hz hpos hmean hdefect
  have hvv' : v=ᵐ[volume] v':=hve.trans hve'.symm
  have hpath:=boundedGuidePath_congr_ae h eta z cache hvi hvi' hvv'
  have hforce:=guideForce_ae_of_velocity_eq (h:=h) heta.le heta1 cache v' v
    (hvv'.symm.mono (fun _ he _ => he))
  have hw:=weak_reference_force_congr hh.le z _ _ hweak hforce
  rw [← hpath] at hw
  refine ⟨v,hvi,hvm,hve,hvb,?_,hw,?_,?_⟩
  · intro t ht
    simpa only [hzero] using hrep t ht
  · intro t
    rw [hpath]
    exact hquery t
  · filter_upwards [hmoment,hforce] with tau ht he htI
    have he' : boundedGuideForce eta cache v' tau=boundedGuideForce eta cache v tau:=he ⟨htI.1.le,htI.2⟩
    simpa only [hpath,← he'] using ht htI

end SqrtDiffusion.CurrentUpper
