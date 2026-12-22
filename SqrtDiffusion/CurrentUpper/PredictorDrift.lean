import SqrtDiffusion.CurrentUpper.DriftGeneralLaw
import SqrtDiffusion.CurrentUpper.PredictorAC
import SqrtDiffusion.CurrentUpper.GuideVelocity

/-! The current predictor supplies every hypothesis of the sharp source drift
comparison, with the literal right-cell speed in the reference forcing. -/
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
theorem source_predictor_drift_of_bounds (S : SourceDriftCalibration)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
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
        IsWeakAdditiveSolution hh.le η z (fun t y => boundedGuideForce η cache speed t-η • y)
          (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
          Prod.snd (affineReference hh.le hη.le (boundedGuidePath h η z cache v hi)) ∧
        (∀ t : Icc (0:ℝ) h,
          ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
            (fun w => affineReference hh.le hη.le (boundedGuidePath h η z cache v hi) w t)=
            (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
              (referenceTilt η t.val) (point (lag η t.val)) (Real.exp (lag η t.val) • cache) g)) ∧
        ∀ᵐ tau : ℝ,∀ ht : tau∈Ioc (0:ℝ) h,
          let t : Icc (0:ℝ) h:=⟨tau,ht.1.le,ht.2⟩
          let ν:=((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
            (fun w => affineReference hh.le hη.le (boundedGuidePath h η z cache v hi) w t)
          let f:=fun y => (1+η) • Channel.posteriorMean prior (s+tau) y-boundedGuideForce η cache speed tau
          MemLp f (ENNReal.ofReal (p.ell d)) ν ∧
            lpNorm f (ENNReal.ofReal (p.ell d)) ν≤(256:ℝ)*Real.sqrt (η*lev)/16 := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz W N point speed hg
  have hgeom:=source_predictor_absolutelyContinuous hh (m:=c.m) (J:=c.Jp) (r:=c.r)
    A.2.2.1 A.2.2.2.1 z cache oracle
  have hdefect : ∀ᵐ u : ℝ,u∈Icc (0:ℝ) h →
      ‖intervalACDerivative h point u-Channel.posteriorMean prior (s+u) (point u)‖≤Real.sqrt (η*lev) := by
    filter_upwards [hgeom.2.2] with u hu huI
    rw [hu huI,norm_sub_rev]
    exact (hg u huI).2.2
  have hpos : ∀ u∈Icc (0:ℝ) h,‖point u-flow u‖≤h*Real.sqrt (η*lev) := by
    intro u hu
    exact (hg u hu).1.trans (by nlinarith only [show (0:ℝ)≤h*Real.sqrt (η*lev) by positivity])
  obtain ⟨v,hvi,hvm,hve,hweak,hquery,hmoment⟩:=source_general_drift_actual_marginal S hd hds hε hε1 hδ hδ1
    hη hη1 prior hDprior hmom hh z cache point hgeom.2.1 hgeom.1 hlo hhi hz hpos
    (fun u hu => (hg u hu).2.1) hdefect
  have hvs : ∀ᵐ u : ℝ,u∈Icc (0:ℝ) h → v u=speed u := by
    filter_upwards [hve,hgeom.2.2] with u hu hd huI
    exact hu.trans (hd huI)
  have hforce:=guideForce_ae_of_velocity_eq hη.le hη1 cache v speed hvs
  refine ⟨v,hvi,hvm,hve,hvs,weak_reference_force_congr hh.le z _ _ hweak hforce,hquery,?_⟩
  filter_upwards [hmoment,hforce] with tau ht he htI
  have he' : boundedGuideForce η cache v tau=boundedGuideForce η cache speed tau:=he ⟨htI.1.le,htI.2⟩
  simpa only [← he',p,c,lev,T,sourceProblemParameters] using ht htI


set_option maxHeartbeats 1600000 in
theorem source_predictor_drift (S : SourceDriftCalibration)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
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
      ∃ v : ℝ → EuclideanSpace ℝ (Fin d),∃ hi : Integrable v volume,
        Measurable v ∧ v=ᵐ[volume] intervalACDerivative h point ∧
        (∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → v t=speed t) ∧
        IsWeakAdditiveSolution hh.le η z (fun t y => boundedGuideForce η cache speed t-η • y)
          (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
          Prod.snd (affineReference hh.le hη.le (boundedGuidePath h η z cache v hi)) ∧
        (∀ t : Icc (0:ℝ) h,
          ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
            (fun w => affineReference hh.le hη.le (boundedGuidePath h η z cache v hi) w t)=
            (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
              (referenceTilt η t.val) (point (lag η t.val)) (Real.exp (lag η t.val) • cache) g)) ∧
        ∀ᵐ tau : ℝ,∀ ht : tau∈Ioc (0:ℝ) h,
          let t : Icc (0:ℝ) h:=⟨tau,ht.1.le,ht.2⟩
          let ν:=((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
            (fun w => affineReference hh.le hη.le (boundedGuidePath h η z cache v hi) w t)
          let f:=fun y => (1+η) • Channel.posteriorMean prior (s+tau) y-boundedGuideForce η cache speed tau
          MemLp f (ENNReal.ofReal (p.ell d)) ν ∧
            lpNorm f (ENNReal.ofReal (p.ell d)) ν≤(256:ℝ)*Real.sqrt (η*lev)/16 := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz hacc W N point speed
  apply source_predictor_drift_of_bounds S hd hds hε hε1 hδ hδ1 hη hη1 prior hDprior hmom hh
    z cache oracle hlo hhi hz
  exact source_predictor_guarantee S.source.source S.source.physical hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle hlo hhi hz hacc

end SqrtDiffusion.CurrentUpper
