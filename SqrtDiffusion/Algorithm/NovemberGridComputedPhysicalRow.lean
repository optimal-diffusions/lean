import SqrtDiffusion.Algorithm.NovemberGridActualReverseComparison
import SqrtDiffusion.Corrector.NovemberRealizedLearnedStep
import SqrtDiffusion.Corrector.NovemberComputedOverflow

/-! End-to-end fixed row: actual exact reverse transition versus the literally executed
computed-guide learned endpoint. The Lᵖ Gaussian condition and the conditional exact
score budget are the only analytic inputs on the rare-event/score errors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d r : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem hgcongr {P Q K : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure K] (h : P=Q) : squaredHellinger P K = squaredHellinger Q K := by subst Q; rfl

/-- Raw-score reading of exactly the channel quantity charged in the global theorem:
the time parameter supplied to the oracle is the physical variance e^{-2t}. -/
theorem recordedMSE_eq_variance_mul_raw (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (t : ℝ) :
    (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z) ∂Channel.outputLaw prior t) =
    ENNReal.ofReal (Oracle.noiseVariance t) *
      ∫⁻ x,ENNReal.ofReal (‖score (Oracle.noiseVariance t) x - Oracle.physicalScore prior t x‖^2)
        ∂Oracle.physicalOutputLaw prior t :=
  Oracle.normalized_score_error_lintegral prior score t

set_option maxHeartbeats 2300000 in
/-- Neither a weak process, a simulator TV estimate, an exact marginal ID, an
expected Gaussian overflow, nor a whole-path integrated score assumption remains. -/
theorem analyticReverse_computedGuide_executedRow (prior : Measure V) [IsProbabilityMeasure prior]
    {Cprior s h η b R pMom M : ℝ} (hCp : 0 ≤ Cprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal Cprior)
    (mesh : NodalMesh r) (w : CellWeights mesh) (z cache : V) (nodeOracle : ℕ → V → V)
    (hzero : mesh.time 0=0) (hstep : ∀ i,mesh.time i < mesh.time (i+1))
    (hweight : ∀ j,Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 < h) (hhN : h ≤ mesh.time N) (hb : s+h ≤ b)
    (hR : 0 < R) (hpMom : 2 ≤ pMom) (rawScore : ℝ → V → V) (hscore : Measurable (Function.uncurry rawScore))
    (hM : 0 ≤ M) (hrow : rowScore (panelTrAll prior hCp hm hη.le b)
      (posteriorScoreError prior (Oracle.normalizedField rawScore)) s (s+h) z ≤ ENNReal.ofReal M)
    (hMom : ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag η t
      let x := glue mesh.time (causalPoint mesh w z cache nodeOracle) z N v
      let vel := glue mesh.time (causalVelocity mesh w z cache nodeOracle) 0 N v
      MemLp (referenceResidual prior s η t x cache vel) (ENNReal.ofReal pMom) (stdGaussian V) ∧
      lpNorm (referenceResidual prior s η t x cache vel) (ENNReal.ofReal pMom) (stdGaussian V) ≤ R/16)
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000)) :
    let force := computedGuideForce mesh w z cache nodeOracle N η
    let mean := computedGuideMean mesh w z cache nodeOracle N η
    let γ := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    let p := physMomentOrder C R η h ε
    let k := physBlockCount C R η h p
    let j := physDepth C p
    let drift := physicalLearnedResidualProgram s η R force
    let K := ((Measure.dirac ()).prod (subdivisionSeedLaw d j k)).map (fun v =>
      (SqrtDiffusion.Algorithm.Execution.ScoreProgram.run rawScore (physPrescribedProgram d drift η η γ C R h p z v.2)).1.1)
    ∃ (_ : IsProbabilityMeasure K),
      squaredHellinger (reverseTransitionKernel (a := s) (b := s+h) prior hCp hm hη.le
        (le_add_of_nonneg_right hh.le) z) K ≤
      90*Real.exp 1*((1/η)*h*(R^2*(16:ℝ)^(-pMom))) + 4*((1+η)^2*M/η) + 4*ε ∧
      ∀ (q : PhysPrescribedSeeds d C R η h p) (out : SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d drift η η γ C R h p z q) out trace →
        (trace.length : ℝ) ≤ (C+1)*p+C*(C+1)*(R^2*h/η)*p^2 := by
  let post := fun u y => Channel.posteriorMean prior (s+u) y
  let force := computedGuideForce mesh w z cache nodeOracle N η
  have hpost : Measurable (fun p : Icc 0 h × V => post p.1 p.2) := (Channel.measurable_posteriorMean prior).comp
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
  have hP := localExactState_isWeak (s := s) prior hCp hm hη.le hh.le z
  rw [← exactGuide_cancel prior s η force] at hP
  have hl := localExactDrift_locallyBounded prior hm s η h
  have hscore' := (localExactScoreLaw_mse_eq_rowScore (s := s) prior hCp hm hη.le hh.le hb z
    (measurable_posteriorScoreError prior (Oracle.measurable_normalizedField hscore))).le.trans hrow
  rw [← localExactState_law (s := s) prior hCp hm hη.le hh.le z] at hscore'
  have hover := computedReference_overflow_of_lpNorm prior (memLp_prior_of_nn_moment prior hm) s mesh w z cache
    nodeOracle hzero hstep hweight hN hη hη1 hh.le hhN hR hpMom hMom
  dsimp only at hover
  have H := computedGuide_realizedLearnedStep mesh w z cache nodeOracle hzero hstep hweight hN s hη hη1 hh hhN
    hR.le post rawScore hpost hscore hP hl hM hscore' C ε hC hε hεhi hcap hover.1
  dsimp only at H ⊢
  obtain ⟨hK,herr,hcost⟩ := H
  let _ := hK
  refine ⟨hK,?_,hcost⟩
  refine (hgcongr (localExactState_endpoint (s := s) prior hCp hm hη.le hh.le z).symm).le.trans (herr.trans ?_)
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hover.2
    (by positivity : 0 ≤ 90*Real.exp 1)) _) _

end SqrtDiffusion.NovemberGridPadding.SinglePath
