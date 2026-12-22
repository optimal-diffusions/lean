import SqrtDiffusion.CurrentUpper.SourceAccurateLocalStep
import SqrtDiffusion.CurrentUpper.ClippingExistence

/-! The literal one-step theorem constructs its clipped and perturbed weak laws. -/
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
theorem source_predictor_local_step_exists (S : SourceDriftCalibration)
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
    let _flow := exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    let _velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
    sourceAccurateBefore mesh s sourceOracleAccuracy (Real.sqrt (η*lev)) z cache oracle
      (SqrtDiffusion.Channel.posteriorMean prior) ((c.Jp+1)*c.m) →
      let W := squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
      let N := (c.Jp+1)*c.m
      let point := sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N
      let speed := sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N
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
      ∃ μP : Measure (Unit × VectorPath s (s+h) (Fin d)),
        ∃ BP : Unit × VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d),
        ∃ hPerturb : IsWeakAdditiveSolution hh.le η z (clippingPerturbedDrift R b g learned)
          (localExactFiltration s h hh.le) μP BP (localExactState prior hDprior hmom hη.le hh.le z),
        SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hPerturb : Measure (EuclideanSpace ℝ (Fin d)))
          (correctorScoreProbability d n s η R h hh.le gamma hgamma force hf score hscore : Measure (EuclideanSpace ℝ (Fin d)))≤
            (2:ℝ)^(1-(p.ell d)) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz hacc W N point speed hmeas force hf b g learned gamma hgamma R n
  have hg:=source_predictor_guarantee S.source.source S.source.physical hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle hlo hhi hz hacc
  obtain ⟨v,hvi,hvm,hve,hvs,hquery,control⟩:=source_predictor_clipping_control S hd hds hε hε1 hδ hδ1
    hη hη1 prior hDprior hmom hh z cache oracle score hscore hlo hhi hz hg
  obtain ⟨μC,BC,hClip⟩:=control.exists_clipped
  obtain ⟨μP,BP,hPerturb⟩:=reverse_clipping_perturbed_exists prior hDprior hmom hη hh.le
    control.radiusPos.le z force learned control.residualBorel control.learnedBorel
  refine ⟨μP,BP,hPerturb,?_⟩
  exact source_predictor_local_step S hd hds hε hε1 hδ hδ1 hη hη1 prior hDprior hmom hh
    z cache oracle score hscore hlo hhi hz hacc hClip hPerturb

end SqrtDiffusion.CurrentUpper
