import SqrtDiffusion.Algorithm.V3ClaimAWireMain

/-!
# The corrector as a Markov kernel on the starting data

`correctorKernel`: for measurable families `z, m, stored` of starting points, cached estimates and stored predictors over a
measurable space `α`, the kernel `a ↦ correctorLaw … (z a) (m a) (stored a)`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin

variable {d J : ℕ} {α : Type*} [MeasurableSpace α]

instance instProbSeedLaw (M k : ℕ) : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
  unfold subdivisionSeedLaw; infer_instance

/-- The simulation parameters of the corrector. -/
abbrev corrM (C R η h εs : ℝ) : ℕ := truncationDepth C (sourceMomentOrder C R η (correctorClock η h) εs)
abbrev corrK (C R η h εs : ℝ) : ℕ :=
  subdivisionCount C R η (correctorClock η h) (sourceMomentOrder C R η (correctorClock η h) εs)

theorem measurable_correctorFun (hJ : 2 ≤ J) (s h η R : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    (z m : α → EuclideanSpace ℝ (Fin d)) (stored : α → CoarseStored J (Fin d))
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (C εs : ℝ) :
    Measurable (fun v : α × (Fin (corrK C R η h εs) → Seed d (corrM C R η h εs)) =>
      retardedReturn hJ s h η (z v.1) (m v.1) (Sum.inr (stored v.1))
        (run score (correctorSubdivisionOracle d (corrM C R η h εs) (corrK C R η h εs) hJ s h η R
          (z v.1) (m v.1) (Sum.inr (stored v.1))
          (correctorClock η h / (corrK C R η h εs : ℝ)) 0 0 v.2)).1.1) := by
  have hsm := measurable_typedSubdivisionOutput hJ s h η R z m (fun a => (Sum.inr (stored a) : CorrectorStored J (Fin d)))
    score hz hm (measurable_inr.comp hp) hscore (corrM C R η h εs) (corrK C R η h εs) (correctorClock η h)
  have hout := measurable_snd.comp hsm
  have hG : Measurable (fun v : α × (Fin (corrK C R η h εs) → Seed d (corrM C R η h εs)) =>
      correctorGuide hJ s h η (z v.1) (m v.1) (Sum.inr (stored v.1)) (s + h)) :=
    measurable_correctorGuide hJ s h η (hz.comp measurable_fst) (hm.comp measurable_fst)
      (measurable_inr.comp (hp.comp measurable_fst)) measurable_const
  exact hG.add (hout.const_smul (Real.exp (-η * h)))

/-- **The corrector kernel**: the law of the corrector's output as a function of the starting data. -/
def correctorKernel (hJ : 2 ≤ J) (s h η R : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z m : α → EuclideanSpace ℝ (Fin d)) (stored : α → CoarseStored J (Fin d)) (C εs : ℝ) :
    Kernel α (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const α (subdivisionSeedLaw d (corrM C R η h εs) (corrK C R η h εs))).map
    (fun v => retardedReturn hJ s h η (z v.1) (m v.1) (Sum.inr (stored v.1))
        (run score (correctorSubdivisionOracle d (corrM C R η h εs) (corrK C R η h εs) hJ s h η R
          (z v.1) (m v.1) (Sum.inr (stored v.1))
          (correctorClock η h / (corrK C R η h εs : ℝ)) 0 0 v.2)).1.1)

theorem correctorKernel_apply (hJ : 2 ≤ J) (s h η R : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    (z m : α → EuclideanSpace ℝ (Fin d)) (stored : α → CoarseStored J (Fin d))
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (C εs : ℝ) (a : α) :
    correctorKernel hJ s h η R score z m stored C εs a =
      correctorLaw hJ s h η R (z a) (m a) (stored a) score C εs := by
  have hF := measurable_correctorFun hJ s h η R score hscore z m stored hz hm hp C εs
  unfold correctorKernel correctorLaw
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left]
  rfl

theorem correctorKernel_isMarkov (hJ : 2 ≤ J) (s h η R : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    (z m : α → EuclideanSpace ℝ (Fin d)) (stored : α → CoarseStored J (Fin d))
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (C εs : ℝ) :
    IsMarkovKernel (correctorKernel hJ s h η R score z m stored C εs) := by
  refine ⟨fun a => ?_⟩
  rw [correctorKernel_apply hJ s h η R score hscore z m stored hz hm hp C εs a]
  exact isProbabilityMeasure_correctorLaw hJ s h η R _ _ _ score hscore C εs

end SqrtDiffusion.Algorithm.V3ClaimAWire
