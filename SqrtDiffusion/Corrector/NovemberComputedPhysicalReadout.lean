import SqrtDiffusion.Corrector.NovemberParameterizedComputedGuide
import SqrtDiffusion.Corrector.NovemberRealizedLearnedStep

/-! Jointly Borel sampler readout on an arbitrary incoming labelled history
and the independent physical corrector tape. Its fixed-label executable
coincides with the exact kernel appearing in the computed one-step H² result. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {L : Type} [MeasurableSpace L] {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem measurable_learnedPhysicalFamily (s : L → ℝ) (hs : Measurable s) (η R : ℝ)
    (force : L → ℝ → E) (hf : Measurable (fun q : L × ℝ => force q.1 q.2))
    (score : ℝ → E → E) (hm : Measurable (Function.uncurry score)) :
    Measurable (fun v : (L × ℝ) × E =>
      (run score (physicalLearnedResidualProgram (s v.1.1) η R (force v.1.1) v.1.2 v.2)).1) := by
  have hu : Measurable (fun q : (L × ℝ) × E => s q.1.1+q.1.2) :=
    (hs.comp (measurable_fst.comp measurable_fst)).add measurable_fst.snd
  have ha := (Oracle.measurable_normalizedField hm).comp (hu.prodMk measurable_snd)
  exact measurable_radialClip measurable_const ((ha.const_smul (1+η)).sub (hf.comp measurable_fst))

def computedGuidePhysicalReadout (m : NodalMesh r) (w : CellWeights m)
    (z c : L → E) (O : L → ℕ → E → E) (N : ℕ)
    (s : L → ℝ) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0 ≤ h) :
    L × PhysPrescribedSeeds d C R η h p → E := fun v =>
  let force := computedGuideForce m w (z v.1) (c v.1) (O v.1) N η
  let mean := computedGuideMean m w (z v.1) (c v.1) (O v.1) N η
  let gamma := fun u => mean (projIcc 0 h hh u)
  let drift := physicalLearnedResidualProgram (s v.1) η R force
  (run score (physPrescribedProgram d drift η η gamma C R h p (z v.1) v.2)).1.1

private theorem measurable_clamped_label (mean : L → ℝ → E) {h : ℝ} (hh : 0≤h)
    (hm : Measurable (fun q : L × ℝ => mean q.1 q.2)) :
    Measurable (fun q : L × ℝ => mean q.1 (projIcc 0 h hh q.2)) := by
  have hclamp : Measurable (fun t : ℝ => (projIcc 0 h hh t : ℝ)) :=
    continuous_subtype_val.measurable.comp continuous_projIcc.measurable
  exact hm.comp (measurable_fst.prodMk (hclamp.comp measurable_snd))

private theorem measurable_congr_fun {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f g : A → B} (hm : Measurable f) (h : ∀ a,f a=g a) : Measurable g := by
  rwa [← funext h]

/-- Jointly Borel *actual output*, including the adaptive causal predictor
values and the actual equal-physical-block corrected endpoint. The label can
contain the initial state, attained selection history, and all nodal seeds. -/
theorem measurable_computedGuidePhysicalReadout (m : NodalMesh r) (w : CellWeights m)
    (z c : L → E) (O : L → ℕ → E → E) (N : ℕ)
    (s : L → ℝ) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s)
    (hO : ∀ k, Measurable (fun q : L × E => O q.1 k q.2))
    (hweight : ∀ j, Continuous (w.weight j)) (hscore : Measurable (Function.uncurry score)) :
    Measurable (computedGuidePhysicalReadout m w z c O N s score η R h C p hh) := by
  let force := fun l => computedGuideForce m w (z l) (c l) (O l) N η
  let mean := fun l => computedGuideMean m w (z l) (c l) (O l) N η
  let gamma := fun l (t : ℝ) => mean l (projIcc 0 h hh t)
  let drift := fun l => physicalLearnedResidualProgram (s l) η R (force l)
  have ⟨hg,hf⟩ := measurable_computedGuideFields m z c O hz hc hO w hweight N η
  have hg' := measurable_clamped_label mean hh hg
  have hd := measurable_learnedPhysicalFamily s hs η R force hf score hscore
  exact PhysicalBlock.measurable_equalBlocksProgram_endpoint d (physDepth C p) (physBlockCount C R η h p)
    drift score η η h gamma hd hg' z hz

omit [MeasurableSpace L] in
/-- No functional approximation is needed to switch from the integrable
primitive in the analysis to the executable clamped stored guide. -/
theorem computedGuidePhysicalReadout_fixed (m : NodalMesh r) (w : CellWeights m)
    (z c : L → E) (O : L → ℕ → E → E) (N : ℕ) (hN : 0 < N)
    (s : L → ℝ) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i < m.time (i+1)) (hweight : ∀ j,Continuous (w.weight j))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N) (l : L) (a : PhysPrescribedSeeds d C R η h p) :
    let mean := computedGuideMean m w (z l) (c l) (O l) N η
    let force := computedGuideForce m w (z l) (c l) (O l) N η
    let γ := extendedGuidePrimitive (z l) (extendedGuideDerivative η h mean force)
    computedGuidePhysicalReadout m w z c O N s score η R h C p hh (l,a) =
      (run score (physPrescribedProgram d (physicalLearnedResidualProgram (s l) η R force)
        η η γ C R h p (z l) a)).1.1 := by
  dsimp only
  rw [computedGuide_globalPrimitive_eq_clamped m w (z l) (c l) (O l) hzero hstep hweight hN hη hη1 hh hhN]
  rfl

/-- Exact joint measurability statement for the global seeded receiver. It
keeps the unit component of the same product tape used in the fixed-row H²
bound, and uses the very same AC guide representative. -/
theorem measurable_computedGuideAnalyzedReadout (m : NodalMesh r) (w : CellWeights m)
    (z c : L → E) (O : L → ℕ → E → E) (N : ℕ) (hN : 0 < N)
    (s : L → ℝ) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s)
    (hO : ∀ k, Measurable (fun q : L × E => O q.1 k q.2))
    (hscore : Measurable (Function.uncurry score))
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i < m.time (i+1)) (hweight : ∀ j,Continuous (w.weight j))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N) :
    Measurable (fun v : L × (Unit × PhysPrescribedSeeds d C R η h p) =>
      let force := computedGuideForce m w (z v.1) (c v.1) (O v.1) N η
      let mean := computedGuideMean m w (z v.1) (c v.1) (O v.1) N η
      let gamma := extendedGuidePrimitive (z v.1) (extendedGuideDerivative η h mean force)
      (run score (physPrescribedProgram d (physicalLearnedResidualProgram (s v.1) η R force)
        η η gamma C R h p (z v.1) v.2.2)).1.1) := by
  let proj : L × (Unit × PhysPrescribedSeeds d C R η h p) → L × PhysPrescribedSeeds d C R η h p :=
    fun v => (v.1,v.2.2)
  have hproj : Measurable proj := measurable_fst.prodMk measurable_snd.snd
  let readout := computedGuidePhysicalReadout m w z c O N s score η R h C p hh
  have hm : Measurable (readout ∘ proj) :=
    (measurable_computedGuidePhysicalReadout m w z c O N s score η R h C p hh hz hc hs hO hweight hscore).comp hproj
  apply measurable_congr_fun hm
  intro v
  exact computedGuidePhysicalReadout_fixed m w z c O N hN s score η R h C p hh hzero hstep hweight
    hη hη1 hhN v.1 v.2.2

end SqrtDiffusion.Corrector.November
