import SqrtDiffusion.CurrentMatching.WindowWeightedOracle
import DiffusionLower.CurrentManuscript.Inputs
import DiffusionLower.CurrentManuscript.Dilation

/-! Actual bounded adjustable-mass inputs, with all-positive-time accuracy. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.SquareRoot.Revised
variable {d n : ℕ}

theorem weightedPrior_norm (S : Cloud d n) (b : ℝ) :
    ∀ᵐ y ∂weightedCloudPrior b S, ‖y‖≤Real.sqrt d := ae_add_measure_iff.2
  ⟨Measure.ae_smul_measure (DiffusionLower.Cloud.Revised.ae_norm_reference_le d) _,
    Measure.ae_smul_measure (ae_norm_empiricalPrior_le S) _⟩

def weightedUnitInput (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {esc b : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1) : Input d d 1 esc := by
  let _ := weightedCloud_probability hd hn S hb.le hb1.le
  exact boundedPointwiseInput hd he.le (weightedCloudPrior b S) (weightedPointwiseOracle b S esc)
    (weightedPrior_norm S b)
    ((measurable_weightedPointwiseOracle hd b esc).comp (measurable_const.prodMk measurable_id))
    (fun t ht x => weightedPointwiseOracle_score_error hd hn S hb hb1 ht he x)

theorem weightedUnitInput_pointwise (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {esc b : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1) :
    weightedUnitInput hd hn S he hb hb1 ∈ allTimePointwiseClass d d 1 esc :=
  fun _ ht x => weightedPointwiseOracle_score_error hd hn S hb hb1 ht he x

theorem weightedPhysicalInput_pointwise (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {esc b δ : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1) (hδ : 0<δ) (hδ1 : δ≤1) :
    unitDilationInput hd hδ hδ1 (weightedUnitInput hd hn S he hb hb1) ∈
      allTimePointwiseClass d d δ esc :=
  unitDilationInput_allTimePointwise hd hδ hδ1 _ (weightedUnitInput_pointwise hd hn S he hb hb1)

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
