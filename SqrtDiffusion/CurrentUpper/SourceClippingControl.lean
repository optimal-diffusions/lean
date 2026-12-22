import SqrtDiffusion.CurrentUpper.DriftGeneralBounded
import SqrtDiffusion.CurrentUpper.DriftGeometry
import SqrtDiffusion.CurrentUpper.GuideLocalBounds
import SqrtDiffusion.CurrentUpper.ClippingControl
import SqrtDiffusion.CurrentUpper.ClippingMarginal

/-! Literal source clipping inputs: every analytic, probabilistic, energy,
Borel and local-boundedness ingredient is derived from the original hypotheses. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_clipping_control (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ eta : ℝ} (hds : 1≤ds) (hε : 0<ε) (hε1 : ε≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d))
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (hzero : curve 0=z)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) :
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
      (∀ t : Icc (0:ℝ) h,
        ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
          (fun w => affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi) w t)=
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
            (referenceTilt eta t.val) (curve (lag eta t.val)) (Real.exp (lag eta t.val) • cache) g)) ∧
      let force:=boundedGuideForce eta cache v
      let b:=fun t y => force t-eta • y
      let g:=fun t y => (1+eta) • Channel.posteriorMean prior (s+t) y-force t
      let learned:=fun t y => (1+eta) • SqrtDiffusion.Oracle.normalizedField score (s+t) y-force t
      ClippingControl (eta:=eta) hh.le z ((256:ℝ)*eps) (p.ell d) b g learned
        (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
        Prod.snd (affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi)) := by
  intro p c lev eps hlo hhi hz hpos hmean hdefect
  let T:=S.source.source.source.tuning
  have hgeom:=source_drift_geometry S hd hds hε hε1 hδ hδ1 heta heta1 hh hlo hhi
  obtain ⟨v,hvi,hvm,hve,hvb,hrep,hweak,hquery,hmoment⟩:=source_general_drift_bounded S hd hds hε hε1 hδ hδ1
    heta heta1 prior hDprior hm hh z cache curve hAC hzero hlo hhi hz hpos hmean hdefect
  refine ⟨v,hvi,hvm,hve,hvb,hrep,hquery,?_⟩
  let force:=boundedGuideForce eta cache v
  let b:=fun t y => force t-eta • y
  let g:=fun t y => (1+eta) • Channel.posteriorMean prior (s+t) y-force t
  let learned:=fun t y => (1+eta) • SqrtDiffusion.Oracle.normalizedField score (s+t) y-force t
  let ref:=affineReference hh.le heta.le (boundedGuidePath h eta z cache v hvi)
  let μ:=(Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))
  let R:=(256:ℝ)*eps
  let M:=eps+3*Real.sqrt lev+Real.exp h*‖cache‖
  let C:=M+3*Real.exp h*‖cache‖
  have hC : 0≤C:=by dsimp [C,M,eps]; positivity
  have hFmeas : Measurable force:=measurable_boundedGuideForce eta cache v hvm
  have hFbound : ∀ u∈Icc (0:ℝ) h,‖force u‖≤C:=fun u hu =>
    boundedGuideForce_bound heta.le heta1 hgeom.2.2.2.2.2.1 cache v hvb hu
  have hlocal:=reference_and_residual_local_bounds (eta:=eta) prior hm s force hFmeas ⟨C,hC,hFbound⟩
  have hlearn : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => learned q.1 q.2) := by
    have hpair : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => (s+q.1,q.2)):=by fun_prop
    have hraw:=(SqrtDiffusion.Oracle.measurable_normalizedField hscore).comp hpair
    exact (hraw.const_smul (1+eta)).sub (hFmeas.comp (measurable_subtype_coe.comp measurable_fst))
  have henergy:=source_clipping_energy T.analytic.amp_pos hgeom.2.2.1 heta hh hgeom.2.2.2.2.1 S.reserve
  have hrefMeas : Measurable ref:=measurable_affineReference hh.le heta.le _
  have hpath : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) h),
      MemLp (clippingPathNorm g u) (ENNReal.ofReal (p.ell d)) (μ.map ref) ∧
        lpNorm (clippingPathNorm g u) (ENNReal.ofReal (p.ell d)) (μ.map ref)≤R/16 :=
    clipping_path_norm_ae μ ref hrefMeas g hlocal.2.2.1 hmoment
  exact {
    etaPos := heta
    radiusPos := henergy.1
    orderFour := hgeom.2.1
    referenceWeak := hweak
    referenceBorel := hlocal.1
    residualBorel := hlocal.2.2.1
    learnedBorel := hlearn
    referenceLocal := hlocal.2.1
    residualLocal := hlocal.2.2.2
    entropyEnergy := henergy.2.1
    densityEnergy := henergy.2.2
    moment := hpath }

end SqrtDiffusion.CurrentUpper
