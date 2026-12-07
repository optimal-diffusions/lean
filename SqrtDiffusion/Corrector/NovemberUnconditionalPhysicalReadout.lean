import SqrtDiffusion.Corrector.NovemberComputedPhysicalReadout

/-! Measurability of the *analytic representative actually passed to the
program* on all addresses, including inadmissible addresses. In contrast to
its pointwise identification with the stored guide on good windows, Borel
measurability requires no relation between the mesh end and the horizon. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {L : Type} [MeasurableSpace L] {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A parameter-dependent Bochner primitive, with moving upper integration limit. -/
theorem measurable_labelPrimitive (z : L → E) (D : L → ℝ → E) (hz : Measurable z)
    (hD : Measurable (fun q : L × ℝ => D q.1 q.2)) :
    Measurable (fun q : L × ℝ => extendedGuidePrimitive (z q.1) (D q.1) q.2) := by
  let S₁ : Set ((L × ℝ) × ℝ) := {v | 0<v.2 ∧ v.2≤v.1.2}
  let S₂ : Set ((L × ℝ) × ℝ) := {v | v.1.2<v.2 ∧ v.2≤0}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.snd)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  let val := fun v : (L × ℝ) × ℝ => D v.1.1 v.2
  have hval : Measurable val := hD.comp (measurable_fst.fst.prodMk measurable_snd)
  have hInt (S : Set ((L × ℝ) × ℝ)) (hS : MeasurableSet S) :
      Measurable (fun q : L × ℝ => ∫ u : ℝ,S.indicator val (q,u)) :=
    (hval.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have h1 (q : L × ℝ) : (fun u : ℝ => S₁.indicator val (q,u)) = (Ioc 0 q.2).indicator (D q.1) := rfl
  have h2 (q : L × ℝ) : (fun u : ℝ => S₂.indicator val (q,u)) = (Ioc q.2 0).indicator (D q.1) := rfl
  have he : (fun q : L × ℝ => z q.1 + ((∫ u : ℝ,S₁.indicator val (q,u)) -
      ∫ u : ℝ,S₂.indicator val (q,u))) =
      (fun q => extendedGuidePrimitive (z q.1) (D q.1) q.2) := by
    funext q
    simp only [extendedGuidePrimitive,intervalIntegral,h1 q,h2 q,integral_indicator measurableSet_Ioc]
  rw [← he]
  exact (hz.comp measurable_fst).add ((hInt S₁ hS₁).sub (hInt S₂ hS₂))

private theorem measurable_labelDerivative (mean force : L → ℝ → E) (η h : ℝ)
    (hm : Measurable (fun q : L × ℝ => mean q.1 q.2)) (hf : Measurable (fun q : L × ℝ => force q.1 q.2)) :
    Measurable (fun q : L × ℝ => extendedGuideDerivative η h (mean q.1) (force q.1) q.2) := by
  have hj : Measurable (fun q : L × ℝ => force q.1 q.2-η • mean q.1 q.2) :=
    hf.sub ((measurable_const (a := η)).smul hm)
  exact hj.indicator (measurable_snd measurableSet_Icc)

private theorem measurable_labelLearnedDrift (s : L → ℝ) (hs : Measurable s) (η R : ℝ)
    (force : L → ℝ → E) (hf : Measurable (fun v : L × ℝ => force v.1 v.2))
    (score : ℝ → E → E) (hm : Measurable (Function.uncurry score)) :
    Measurable (fun v : (L × ℝ) × E =>
      (run score (physicalLearnedResidualProgram (s v.1.1) η R (force v.1.1) v.1.2 v.2)).1) := by
  have hu : Measurable (fun q : (L × ℝ) × E => s q.1.1+q.1.2) :=
    (hs.comp (measurable_fst.comp measurable_fst)).add measurable_fst.snd
  have ha := (Oracle.measurable_normalizedField hm).comp (hu.prodMk measurable_snd)
  exact measurable_radialClip measurable_const ((ha.const_smul (1+η)).sub (hf.comp measurable_fst))

/-- Unconditional joint measurability of every analytic-program row,
without probability-one, good-history, truncation or schedule premises. -/
theorem measurable_computedGuideAnalyzedReadout_all (m : NodalMesh r) (w : CellWeights m)
    (z c : L → E) (O : L → ℕ → E → E) (N : ℕ)
    (s : L → ℝ) (score : ℝ → E → E) (η R h C p : ℝ)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s)
    (hO : ∀ k, Measurable (fun q : L × E => O q.1 k q.2))
    (hscore : Measurable (Function.uncurry score)) (hweight : ∀ j,Continuous (w.weight j)) :
    Measurable (fun v : L × (Unit × PhysPrescribedSeeds d C R η h p) =>
      let force := computedGuideForce m w (z v.1) (c v.1) (O v.1) N η
      let mean := computedGuideMean m w (z v.1) (c v.1) (O v.1) N η
      let gamma := extendedGuidePrimitive (z v.1) (extendedGuideDerivative η h mean force)
      (run score (physPrescribedProgram d (physicalLearnedResidualProgram (s v.1) η R force)
        η η gamma C R h p (z v.1) v.2.2)).1.1) := by
  let force := fun l => computedGuideForce m w (z l) (c l) (O l) N η
  let mean := fun l => computedGuideMean m w (z l) (c l) (O l) N η
  have ⟨hg,hf⟩ := measurable_computedGuideFields m z c O hz hc hO w hweight N η
  let D := fun l => extendedGuideDerivative η h (mean l) (force l)
  let gamma := fun l => extendedGuidePrimitive (z l) (D l)
  let drift := fun l => physicalLearnedResidualProgram (s l) η R (force l)
  have hp := measurable_labelPrimitive z D hz (measurable_labelDerivative mean force η h hg hf)
  have hd := measurable_labelLearnedDrift s hs η R force hf score hscore
  let G := fun q : L × PhysPrescribedSeeds d C R η h p =>
    (run score (physPrescribedProgram d (drift q.1) η η (gamma q.1) C R h p (z q.1) q.2)).1.1
  have hG : Measurable G := PhysicalBlock.measurable_equalBlocksProgram_endpoint d
    (physDepth C p) (physBlockCount C R η h p) drift score η η h gamma hd hp z hz
  let proj : L × (Unit × PhysPrescribedSeeds d C R η h p) → L × PhysPrescribedSeeds d C R η h p :=
    fun v => (v.1,v.2.2)
  have hj : Measurable proj := measurable_fst.prodMk measurable_snd.snd
  change Measurable (G ∘ proj)
  exact hG.comp hj
end SqrtDiffusion.Corrector.November
