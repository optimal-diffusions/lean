import SqrtDiffusion.Corrector.NovemberUnconditionalPhysicalReadout
import SqrtDiffusion.Predictor.NovemberCausalQueries

/-! Concrete source-law readout using the actual one-raw-score cached
posterior and one perturbed, rescaled physical score instruction per paid
node, against an arbitrary measurable previously drawn nodal tape. -/

open MeasureTheory SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation.PhysicalTime
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The single primal score instruction at a realized perturbed nominal node.
Both the physical variance/point and normalized output are supplied by normalizedAsk. -/
def paidGaussianNode (m : NodalMesh r) (s a : ℝ) (cache : E) (g : ℕ → E) (i : ℕ) (x : E) :
    ScoreProgram (Fin d) E :=
  (normalizedAsk (⟨nodeQueryTime s (m.time i) a,nodeQueryPoint (m.time i) a x cache (g i)⟩ :
    Oracle.ScoreEvaluation (ι := Fin d))).map (fun v => (nodeQueryScale a)⁻¹ • v)

theorem paidGaussianNode_exactCalls (m : NodalMesh r) (s a : ℝ) (cache : E) (g : ℕ → E) (i : ℕ) (x : E) :
    ExactCalls 1 (paidGaussianNode m s a cache g i x) := (normalizedAsk_exactCalls _).map _

/-- No equality of posterior oracles is postulated: one raw score instruction
realizes exactly the original monadic Gaussian nodal query on the frozen tape. -/
theorem paidGaussianNode_run (m : NodalMesh r) (s a : ℝ) (cache : E) (g : ℕ → E)
    (score : ℝ → E → E) (i : ℕ) (x : E) :
    (run score (paidGaussianNode m s a cache g i x)).1 =
      gaussianNodalOracle (M := Id) m s a cache (fun j => g j)
        (fun u y => Oracle.normalizedField score u y) i x := rfl

/-- Primitive measurability for seeded nodal responses. The label may change
the start time, precision, cached mean and nodal noise simultaneously. -/
theorem measurable_paidGaussianNode (m : NodalMesh r) (s a : L → ℝ) (c : L → E)
    (g : L → ℕ → E) (score : ℝ → E → E) (hs : Measurable s) (ha : Measurable a)
    (hc : Measurable c) (hg : ∀ j,Measurable (fun l => g l j))
    (hscore : Measurable (Function.uncurry score)) (i : ℕ) :
    Measurable (fun q : L × E => (run score (paidGaussianNode m (s q.1) (a q.1) (c q.1) (g q.1) i q.2)).1) := by
  have ha' : Measurable (fun q : L × E => a q.1) := ha.comp measurable_fst
  have hb : Measurable (fun q : L × E => nodeQueryScale (a q.1)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add ha')
  have hu : Measurable (fun q : L × E => nodeQueryTime (s q.1) (m.time i) (a q.1)) :=
    ((hs.comp measurable_fst).add measurable_const).add (Real.measurable_log.comp hb)
  have hx : Measurable (fun q : L × E => nodeQueryPoint (m.time i) (a q.1) q.2 (c q.1) (g q.1 i)) :=
    hb.inv.smul ((measurable_snd.add ((ha'.mul measurable_const).smul (hc.comp measurable_fst))).add
      ((Real.continuous_sqrt.measurable.comp ha').smul ((hg i).comp measurable_fst)))
  exact hb.inv.smul ((Oracle.measurable_normalizedField hscore).comp (hu.prodMk hx))

/-- Joint measurability for the exact manuscript cache and frozen Gaussian
nodal tape, at every address. Only the physical score and primitive coordinate
maps need to be Borel. There is no supplied cache, node, guide or output-measure
regularity, and no good-record/validity hypothesis. -/
theorem measurable_paidGaussianCorrector (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z : L → E) (s a : L → ℝ) (g : L → ℕ → E) (score : ℝ → E → E) (η R h C p : ℝ)
    (hz : Measurable z) (hs : Measurable s) (ha : Measurable a)
    (hg : ∀ j,Measurable (fun l => g l j)) (hscore : Measurable (Function.uncurry score))
    (hweight : ∀ j,Continuous (w.weight j)) :
    let cache := fun l => Oracle.normalizedField score (s l) (z l)
    let node := fun l i x => (run score (paidGaussianNode m (s l) (a l) (cache l) (g l) i x)).1
    Measurable (fun v : L × (Unit × PhysPrescribedSeeds d C R η h p) =>
      let force := computedGuideForce m w (z v.1) (cache v.1) (node v.1) N η
      let mean := computedGuideMean m w (z v.1) (cache v.1) (node v.1) N η
      let gamma := extendedGuidePrimitive (z v.1) (extendedGuideDerivative η h mean force)
      (run score (physPrescribedProgram d (physicalLearnedResidualProgram (s v.1) η R force)
        η η gamma C R h p (z v.1) v.2.2)).1.1) := by
  intro cache node
  have hc : Measurable cache := (Oracle.measurable_normalizedField hscore).comp (hs.prodMk hz)
  have hn := measurable_paidGaussianNode m s a cache g score hs ha hc hg hscore
  exact measurable_computedGuideAnalyzedReadout_all m w z cache node N s score η R h C p hz hc hs hn hscore hweight

end SqrtDiffusion.Corrector.November
