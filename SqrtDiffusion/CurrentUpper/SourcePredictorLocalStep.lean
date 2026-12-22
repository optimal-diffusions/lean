import SqrtDiffusion.CurrentUpper.PredictorClippingControl
import SqrtDiffusion.CurrentUpper.CorrectorLocalStep
import SqrtDiffusion.CurrentUpper.CorrectorMeanAccess
import SqrtDiffusion.CurrentUpper.GuidePrimitive

/-! Literal source one-step endpoint: actual right-cell forcing, original
predictor Gaussian mean, raw physical score program, and depth ceil(2 ell). -/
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
theorem source_predictor_local_step_of_bounds (S : SourceDriftCalibration)
    {ΩC ΩP : Type*} [MeasurableSpace ΩC] [MeasurableSpace ΩP]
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
      let hmeas:=source_predictor_measurable hh (m:=c.m) (J:=c.Jp) (r:=c.r) A.2.2.1 A.2.2.2.1 z cache oracle
      let force:=boundedGuideForce η cache speed
      let hf:=measurable_boundedGuideForce η cache speed hmeas.2
      let b:=fun t y => force t-η • y
      let g:=fun t y => (1+η) • Channel.posteriorMean prior (s+t) y-force t
      let learned:=scoreResidual η force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y)
      let gamma:=sourceCurveMean η cache point
      let hgamma:=measurable_sourceCurveMean η cache point hmeas.1
      let R:=(256:ℝ)*Real.sqrt (η*lev)
      let n:=Nat.ceil (2*(p.ell d))
      ∀ {FC : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩC)}
        {FP : Filtration (Icc (0:ℝ) h) (inferInstance : MeasurableSpace ΩP)}
        {μC : Measure ΩC} {μP : Measure ΩP}
        {BC ZC : ΩC → VectorPath 0 h (Fin d)} {BP ZP : ΩP → VectorPath 0 h (Fin d)}
        (_hClip : IsWeakAdditiveSolution hh.le η z (driftPlus b (correctorClippedField s η R force score)) FC μC BC ZC)
        (hPerturb : IsWeakAdditiveSolution hh.le η z (clippingPerturbedDrift R b g learned) FP μP BP ZP),
        SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hPerturb : Measure (EuclideanSpace ℝ (Fin d)))
          (correctorScoreProbability d n s η R h hh.le gamma hgamma force hf score hscore : Measure (EuclideanSpace ℝ (Fin d)))≤
            (2:ℝ)^(1-(p.ell d)) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz W N point speed hg hmeas force hf b g learned gamma hgamma R n FC FP μC μP BC ZC BP ZP hClip hPerturb
  obtain ⟨v,hvi,hvm,hve,hvs,hquery,control⟩:=source_predictor_clipping_control S hd hds hε hε1 hδ hδ1
    hη hη1 prior hDprior hmom hh z cache oracle score hscore hlo hhi hz hg
  have hgeom:=source_drift_geometry S hd hds hε hε1 hδ hδ1 hη hη1 hh hlo hhi
  have hac:=source_predictor_absolutelyContinuous hh (m:=c.m) (J:=c.Jp) (r:=c.r) A.2.2.1 A.2.2.2.1 z cache oracle
  have hzero : point 0 = z := hac.1
  have hrep : ∀ t∈Icc (0:ℝ) h,point t=z+∫ u in (0:ℝ)..t,v u := by
    intro t ht
    simpa only [hzero] using ac_primitive_of_velocity_eq hh.le point v hac.2.1 hve t ht
  let M:=Real.sqrt (η*lev)+3*Real.sqrt lev+Real.exp h*‖cache‖
  let C:=M+3*Real.exp h*‖cache‖
  have hM : 0≤M:=by dsimp [M]; positivity
  have hC : 0≤C:=by dsimp [C]; positivity
  have hsBound : ∀ t∈Icc (0:ℝ) h,‖speed t‖≤M:=source_speed_bound
    (fun t => Channel.posteriorMean prior (s+t) (point t)) speed cache
    (fun t ht => (hg t ht).2.1) (fun t ht => (hg t ht).2.2)
  have hFbound : ∀ u∈Icc (0:ℝ) h,‖force u‖≤C:=fun u hu =>
    guideForce_bound_on_panel hη.le hη1 hgeom.2.2.2.2.2.1 hM cache speed hsBound hu
  have hbase:=parametrix_sourceGuide_eq_affineMean hh.le hη hC z force
    (hf.comp measurable_subtype_coe) hFbound (boundedGuidePath h η z cache v hvi) control.referenceWeak
  have hcurve:=boundedGuideMean_eq_sourceCurveMean hη.le hη1 z cache point v hrep
  have hmean : EqOn (parametrixSourceGuide η h z force) gamma (Icc (0:ℝ) h) := by
    intro t ht
    have H:=hbase ht
    rw [forcingExtension_of_mem hh.le _ ht] at H
    exact H.trans (hcurve ht)
  have hdepth:=source_corrector_depth T.analytic.amp_pos hgeom.2.2.1 hη hh hgeom.2.1 hgeom.2.2.2.1 S.reserve
  have hbudget : R^2*h/η*((n:ℝ)+1)≤1/128 := by
    have he : R^2*h/η*((n:ℝ)+1)=h*R^2/η*((n+1:ℕ):ℝ):=by push_cast; ring
    rw [he]
    exact hdepth.2.1
  exact corrector_local_step hh.le hC z force hf hFbound g score hscore control hClip hPerturb
    n hdepth.1 hbudget hdepth.2.2 gamma hgamma hmean

end SqrtDiffusion.CurrentUpper
