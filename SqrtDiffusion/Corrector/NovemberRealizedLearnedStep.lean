import SqrtDiffusion.Corrector.NovemberPhysicalWeakEndpoint
import SqrtDiffusion.Corrector.NovemberExecutableGuide

/-! The fixed, computed November predictor and literal physical sampler in
one local Hellinger theorem. No learned weak-path realization, endpoint-TV
bound, or execution-law premise is supplied by the caller. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ} {h η R : ℝ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem measurable_physical_score_window (f : ℝ → E → E) (hf : Measurable (Function.uncurry f))
    (s : ℝ) : Measurable (fun q : Icc (0:ℝ) h × E => f (s+q.1) q.2) :=
  hf.comp ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)

set_option maxHeartbeats 1600000 in
/-- Fully implemented conditional step. The remaining hypotheses are on the
true Gaussian/score error, source smallness, and the exact diffusion. Every
learned simulator evaluation is an actual physical score oracle query. -/
theorem computedGuide_realizedLearnedStep
    (mesh : NodalMesh r) (w : CellWeights mesh) (z cache : E) (nodeOracle : ℕ → E → E)
    (hzero : mesh.time 0 = 0) (hstep : ∀ i,mesh.time i < mesh.time (i+1))
    (hweight : ∀ j,Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (s : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 < h) (hhN : h ≤ mesh.time N) (hR : 0 ≤ R)
    (post rawScore : ℝ → E → E) (hpost : Measurable (fun p : Icc 0 h × E => post p.1 p.2))
    (hscore : Measurable (Function.uncurry rawScore))
    {FP : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)} {μP : Measure Ω}
    {BP ZP : Ω → VectorPath 0 h (Fin d)}
    (hP : let force := computedGuideForce mesh w z cache nodeOracle N η
      IsWeakAdditiveSolution hh.le η z (driftPlus (fun u y => force u-η • y)
        (scoreResidual η force post)) FP μP BP ZP)
    (hPLocal : IsLocallyBoundedDrift h (fun u y => (1+η) • post u y - η • y))
    {M : ℝ} (hM : 0 ≤ M)
    (hmse : (∫⁻ u in Icc (0:ℝ) h,∫⁻ y,ENNReal.ofReal (‖Oracle.normalizedField rawScore (s+u) y-post u y‖^2)
      ∂(μP.map ZP).map (fun v => forcingExtension hh.le v u)) ≤ ENNReal.ofReal M)
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000))
    (hInt : let force := computedGuideForce mesh w z cache nodeOracle N η
      let path := computedGuidePath mesh w z cache nodeOracle hzero hstep hweight hN hη.le hη1 hh.le hhN
      let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map (affineReference hh.le hη.le path)
      Integrable (exactClippingOverflow η R (fun u y => force u-η • y) (scoreResidual η force post)) G) :
    let force := computedGuideForce mesh w z cache nodeOracle N η
    let mean := computedGuideMean mesh w z cache nodeOracle N η
    let γ := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    let p := physMomentOrder C R η h ε
    let k := physBlockCount C R η h p
    let j := physDepth C p
    let drift := physicalLearnedResidualProgram s η R force
    let K := ((Measure.dirac ()).prod (subdivisionSeedLaw d j k)).map (fun v =>
      (run rawScore (physPrescribedProgram d drift η η γ C R h p z v.2)).1.1)
    let path := computedGuidePath mesh w z cache nodeOracle hzero hstep hweight hN hη.le hη1 hh.le hhN
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map (affineReference hh.le hη.le path)
    let A := exactClippingOverflow η R (fun u y => force u-η • y) (scoreResidual η force post)
    let _ : IsProbabilityMeasure μP := hP.brownian.probability
    ∃ (_ : IsProbabilityMeasure K), squaredHellinger ((μP.map ZP).map (fun v => v ⟨h,hh.le,le_rfl⟩)) K ≤
      90*Real.exp 1*(∫ v,A v ∂G) + 4*((1+η)^2*M/η) + 4*ε ∧
      ∀ (q : PhysPrescribedSeeds d C R η h p) (out : SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d drift η η γ C R h p z q) out trace →
          (trace.length : ℝ) ≤ (C+1)*p+C*(C+1)*(R^2*h/η)*p^2 := by
  let : IsProbabilityMeasure μP := hP.brownian.probability
  let force := computedGuideForce mesh w z cache nodeOracle N η
  let b := fun (u : ℝ) (y : E) => force u - η • y
  let mLearn := fun (u : ℝ) (y : E) => Oracle.normalizedField rawScore (s+u) y
  have hF := computedGuideForce_measurable mesh w z cache nodeOracle hweight N η
  have hFI : Measurable (fun t : Icc 0 h => force t) := hF.comp measurable_subtype_coe
  have hFb := computedGuideForce_bounded mesh w z cache nodeOracle hweight N η h
  have hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2) :=
    (hFI.comp measurable_fst).sub (measurable_snd.const_smul η)
  have hbLoc : IsLocallyBoundedDrift h b := by
    have hl := locallyBounded_add_bounded_time (h := h) force (fun _ y => -(η • y))
      ((continuous_snd.const_smul η).neg) hFb
    simpa only [b,sub_eq_add_neg,add_comm] using hl
  have hpeq : driftPlus b (scoreResidual η force post) = (fun u y => (1+η) • post u y-η • y) := by
    funext u y
    have cancel (a b c : E) : (a-b)+(c-a)=c-b := by abel
    exact cancel _ _ _
  have hpL : IsLocallyBoundedDrift h (driftPlus b (scoreResidual η force post)) := by rw [hpeq]; exact hPLocal
  have hL : Measurable (fun p : Icc 0 h × E => mLearn p.1 p.2) :=
    measurable_physical_score_window (Oracle.normalizedField rawScore) (Oracle.measurable_normalizedField hscore) s
  have hfn : Measurable (fun p : Icc 0 h × E => clipField R (scoreResidual η force mLearn) p.1 p.2) :=
    measurable_radialClip measurable_const ((hL.const_smul (1+η)).sub (hFI.comp measurable_fst))
  have hG := computedGuideReference_weak mesh w z cache nodeOracle hzero hstep hweight hN
    hη.le hη1 hh.le hhN
  dsimp only at hG
  have hQ := weakSolution_of_clipped_tilt hη hG (clipField R (scoreResidual η force mLearn)) hfn R hR
    (fun _ _ => norm_radialClip_le hR _)
  dsimp only at hQ
  let _ := hQ.brownian.probability
  obtain ⟨hK,htv,hcost⟩ := computedGuide_equalBlock_TV_of_weak mesh w z cache nodeOracle hzero hstep
    hweight hN s hη hη1 hh hhN hR rawScore hscore hQ C ε hC hε hεhi
  let _ := hK
  refine ⟨hK,?_,hcost⟩
  exact learnedClipped_implementedEndpoint_of_overflow hη hR b force post mLearn hb hFI hpost hL
    hbLoc hpL hG hP hQ hM hmse (by positivity) (by linarith) hcap hInt _
    (continuous_eval_const (⟨h,hh.le,le_rfl⟩ : Icc 0 h)).measurable _ htv

end SqrtDiffusion.Corrector.November
