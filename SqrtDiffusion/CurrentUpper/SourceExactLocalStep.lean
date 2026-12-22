import SqrtDiffusion.CurrentUpper.SourceLocalStepExistence
import SqrtDiffusion.CurrentUpper.ClippingExactReverse

/-! Actual exact reverse transition approximated by the literal physical source corrector. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

private theorem tv_congr_left {X : Type*} [MeasurableSpace X]
    {P Q K : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure K] (he : P=Q) :
    SqrtDiffusion.totalVariationDistance P K=SqrtDiffusion.totalVariationDistance Q K := by
  subst Q
  rfl

set_option maxHeartbeats 1600000 in
theorem source_predictor_exact_local_step (S : SourceDriftCalibration)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score))
    (hExact : ∀ t∈Icc (0:ℝ) h,∀ y,
      SqrtDiffusion.Oracle.normalizedField score (s+t) y=Channel.posteriorMean prior (s+t) y) :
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
      let _b:=fun t y => force t-η • y
      let _g:=fun t y => (1+η) • Channel.posteriorMean prior (s+t) y-force t
      let _learned:=scoreResidual η force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y)
      let gamma:=sourceCurveMean η cache point
      let hgamma:=measurable_sourceCurveMean η cache point hmeas.1
      let R:=(256:ℝ)*Real.sqrt (η*lev)
      let n:=Nat.ceil (2*(p.ell d))
      SqrtDiffusion.totalVariationDistance (reverseTransitionKernel (a:=s) (b:=s+h) prior hDprior hmom hη.le (le_add_of_nonneg_right hh.le) z)
          (correctorScoreProbability d n s η R h hh.le gamma hgamma force hf score hscore : Measure (EuclideanSpace ℝ (Fin d)))≤
            (2:ℝ)^(1-(p.ell d)) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz hacc W N point speed hmeas force hf b g learned gamma hgamma R n
  obtain ⟨μP,BP,hPerturb,htv⟩:=source_predictor_local_step_exists S hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle score hscore hlo hhi hz hacc
  have hp:=reverse_clipping_exact_pathLaw prior hDprior hmom hη hh.le z force
    (hf.comp measurable_subtype_coe) learned hPerturb (fun t y => by
      change (1+η) • SqrtDiffusion.Oracle.normalizedField score (s+t.val) y-force t.val=
        (1+η) • Channel.posteriorMean prior (s+t.val) y-force t.val
      rw [hExact t t.property y])
  rw [← localExactState_law (s:=s) prior hDprior hmom hη.le hh.le z] at hp
  let ev : VectorPath 0 h (Fin d) → EuclideanSpace ℝ (Fin d):=fun w => w ⟨h,hh.le,le_rfl⟩
  have hev : Measurable ev:=ContinuousMap.measurable_eval _
  have he:=congrArg (fun ν : Measure (VectorPath 0 h (Fin d)) => ν.map ev) hp
  rw [Measure.map_map hev hPerturb.measurable] at he
  have hend:=he.trans (localExactState_endpoint (s:=s) prior hDprior hmom hη.le hh.le z)
  change (parametrixWeakEndpoint hPerturb : Measure (EuclideanSpace ℝ (Fin d)))=_ at hend
  have heq:=tv_congr_left (K:=(correctorScoreProbability d n s η R h hh.le gamma hgamma force hf score hscore :
    Measure (EuclideanSpace ℝ (Fin d)))) hend
  exact heq.symm.trans_le htv

end SqrtDiffusion.CurrentUpper
