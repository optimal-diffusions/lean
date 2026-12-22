import SqrtDiffusion.CurrentUpper.SourceSiteSelection
import SqrtDiffusion.CurrentUpper.SourceLocalStepExistence

/-! The literal four-test event supplies the actual selected source local
step, with constructed perturbed law and physical ceil(2ell)-score output. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem sourceGoodSite_local_step (S : SourceDriftCalibration) {d : ℕ}
    {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
    (P : SourceSiteProblem S.source d prior) (v : P.Data) (hv : P.Good v) :
    let j:=P.selectedLevel v
    let hj:=P.selectedLevel_allowed v
    let Q:=P.atLength j hj
    let T:=S.source.source.source.tuning
    let c:=Q.config
    let h:=Q.h
    let s:=Q.s
    let eta:=Q.eta
    let cache:=Q.cache v.1
    let oracle:=Q.rawOracle (v.1,v.2.2 j)
    let A:=T.mesh Q.heta Q.heta_one
    let mesh:=Q.mesh
    let raw:=sourceOracle mesh cache oracle
    let W:=squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
    let N:=(c.Jp+1)*c.m
    let point:=sourceRightGlue mesh.time (causalPoint mesh W v.1 cache raw) v.1 N
    let speed:=sourceRightGlue mesh.time (causalVelocity mesh W v.1 cache raw) 0 N
    let hmeas:=source_predictor_measurable Q.hh (m:=c.m) (J:=c.Jp) (r:=c.r) A.2.2.1 A.2.2.2.1 v.1 cache oracle
    let force:=boundedGuideForce eta cache speed
    let hf:=measurable_boundedGuideForce eta cache speed hmeas.2
    let b:=fun t y => force t-eta • y
    let g:=fun t y => (1+eta) • Channel.posteriorMean prior (s+t) y-force t
    let learned:=scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField P.score (s+u) y)
    let gamma:=sourceCurveMean eta cache point
    let hgamma:=measurable_sourceCurveMean eta cache point hmeas.1
    let R:=(256:ℝ)*Q.tolerance
    let n:=Nat.ceil (2*Q.ell)
    ∃ μP : Measure (Unit × VectorPath s (s+h) (Fin d)),
      ∃ BP : Unit × VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d),
      ∃ hPerturb : IsWeakAdditiveSolution Q.hh.le eta v.1 (clippingPerturbedDrift R b g learned)
        (localExactFiltration s h Q.hh.le) μP BP (localExactState prior Q.hDprior Q.moment Q.heta.le Q.hh.le v.1),
      SqrtDiffusion.totalVariationDistance (parametrixWeakEndpoint hPerturb : Measure (EuclideanSpace ℝ (Fin d)))
        (correctorScoreProbability d n s eta R h Q.hh.le gamma hgamma force hf P.score P.score_measurable :
          Measure (EuclideanSpace ℝ (Fin d)))≤(2:ℝ)^(1-Q.ell) := by
  intro j hj Q T c h s eta cache oracle A mesh raw W N point speed hmeas force hf b g learned gamma hgamma R n
  have hgood:=P.good_selected v hv
  exact source_predictor_local_step_exists S P.hd P.hds P.hepsilon P.hepsilon_one P.hdelta P.hdelta_one
    P.heta P.heta_one prior P.hDprior P.moment Q.hh v.1 cache oracle P.score P.score_measurable
    Q.lower Q.upper hgood.1 hgood.2.1

end SqrtDiffusion.CurrentUpper
