import SqrtDiffusion.CurrentUpper.PredictorDrift
import SqrtDiffusion.CurrentUpper.PredictorGuideBounds
import SqrtDiffusion.CurrentUpper.SourceClippingControl

/-! Literal predictor clipping control uses the implemented right-cell speed
in F and both true and approximate residuals, with the same actual reference. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_predictor_clipping_control (S : SourceDriftCalibration)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) :
    let T := S.source.source.source.tuning
    let p := T.nativeTable.install S.source.source.Cstar ds ε δ η
    let c := p.config d
    let Creg := sourceRegularityCoefficient T.analytic.amp
    let lev := 4*c.sigma/h
    let A := T.mesh hη hη1
    let mesh := squareMesh h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
    let raw := sourceOracle mesh cache oracle
    let flow := exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    let _velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
      let W := squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
      let N := (c.Jp+1)*c.m
      let point := sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N
      let speed := sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N
      (∀ t∈Icc (0:ℝ) h,
        ‖point t-flow t‖≤h*Real.sqrt (η*lev)/2 ∧
        ‖Channel.posteriorMean prior (s+t) (point t)-Real.exp t • cache‖≤3*Real.sqrt lev ∧
        ‖Channel.posteriorMean prior (s+t) (point t)-speed t‖≤Real.sqrt (η*lev)) →
      ∃ v : ℝ → EuclideanSpace ℝ (Fin d),∃ hi : Integrable v volume,
        Measurable v ∧ v=ᵐ[volume] intervalACDerivative h point ∧
        (∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → v t=speed t) ∧
        (∀ t : Icc (0:ℝ) h,
          ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
            (fun w => affineReference hh.le hη.le (boundedGuidePath h η z cache v hi) w t)=
            (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
              (referenceTilt η t.val) (point (lag η t.val)) (Real.exp (lag η t.val) • cache) g)) ∧
        let force:=boundedGuideForce η cache speed
        let b:=fun t y => force t-η • y
        let g:=fun t y => (1+η) • Channel.posteriorMean prior (s+t) y-force t
        let learned:=fun t y => (1+η) • SqrtDiffusion.Oracle.normalizedField score (s+t) y-force t
        ClippingControl (eta:=η) hh.le z ((256:ℝ)*Real.sqrt (η*lev)) (p.ell d) b g learned
          (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
          Prod.snd (affineReference hh.le hη.le (boundedGuidePath h η z cache v hi)) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz W N point speed hg
  obtain ⟨v,hvi,hvm,hve,hvs,hweak,hquery,hmoment⟩:=source_predictor_drift_of_bounds S hd hds hε hε1 hδ hδ1
    hη hη1 prior hDprior hmom hh z cache oracle hlo hhi hz hg
  refine ⟨v,hvi,hvm,hve,hvs,hquery,?_⟩
  have hgeom:=source_drift_geometry S hd hds hε hε1 hδ hδ1 hη hη1 hh hlo hhi
  have hmeas:=source_predictor_measurable hh (m:=c.m) (J:=c.Jp) (r:=c.r) A.2.2.1 A.2.2.2.1 z cache oracle
  let eps:=Real.sqrt (η*lev)
  let force:=boundedGuideForce η cache speed
  let b:=fun t y => force t-η • y
  let g:=fun t y => (1+η) • Channel.posteriorMean prior (s+t) y-force t
  let learned:=fun t y => (1+η) • SqrtDiffusion.Oracle.normalizedField score (s+t) y-force t
  let ref:=affineReference hh.le hη.le (boundedGuidePath h η z cache v hvi)
  let μ:=(Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))
  let R:=(256:ℝ)*eps
  let M:=eps+3*Real.sqrt lev+Real.exp h*‖cache‖
  let C:=M+3*Real.exp h*‖cache‖
  have hM : 0≤M:=by dsimp [M,eps]; positivity
  have hC : 0≤C:=by dsimp [C]; positivity
  have hsBound : ∀ t∈Icc (0:ℝ) h,‖speed t‖≤M:=source_speed_bound
    (fun t => Channel.posteriorMean prior (s+t) (point t)) speed cache
    (fun t ht => (hg t ht).2.1) (fun t ht => (hg t ht).2.2)
  have hFmeas : Measurable force:=measurable_boundedGuideForce η cache speed hmeas.2
  have hFbound : ∀ u∈Icc (0:ℝ) h,‖force u‖≤C:=fun u hu =>
    guideForce_bound_on_panel hη.le hη1 hgeom.2.2.2.2.2.1 hM cache speed hsBound hu
  have hlocal:=reference_and_residual_local_bounds (eta:=η) prior hmom s force hFmeas ⟨C,hC,hFbound⟩
  have hlearn : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => learned q.1 q.2) := by
    have hpair : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => (s+q.1,q.2)):=by fun_prop
    have hraw:=(SqrtDiffusion.Oracle.measurable_normalizedField hscore).comp hpair
    exact (hraw.const_smul (1+η)).sub (hFmeas.comp (measurable_subtype_coe.comp measurable_fst))
  have henergy:=source_clipping_energy T.analytic.amp_pos hgeom.2.2.1 hη hh hgeom.2.2.2.2.1 S.reserve
  have hrefMeas : Measurable ref:=measurable_affineReference hh.le hη.le _
  have hpath : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) h),
      MemLp (clippingPathNorm g u) (ENNReal.ofReal (p.ell d)) (μ.map ref) ∧
        lpNorm (clippingPathNorm g u) (ENNReal.ofReal (p.ell d)) (μ.map ref)≤R/16 :=
    clipping_path_norm_ae μ ref hrefMeas g hlocal.2.2.1 hmoment
  exact {
    etaPos := hη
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
