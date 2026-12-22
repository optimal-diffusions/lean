import SqrtDiffusion.CurrentMatching.WindowPreprocessingInputs
import DiffusionLower.CurrentManuscript.HiddenFamily

/-! Adjustable-mass witnesses on the current dyadic size grid. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.SquareRoot.Revised DiffusionLower.Cloud.Revised
variable {d K : ℕ}

def weightedDyadicOracle (h : DyadicHidden d K) (b esc : ℝ) : Field d :=
  weightedPointwiseOracle b h.2 esc

theorem measurable_weightedDyadicOracle (hd : 1≤d) (b esc : ℝ) :
    Measurable (fun p : DyadicHidden d K × Query d => weightedDyadicOracle p.1 b esc p.2.1 p.2.2) :=
  measurable_dyadic_joint
    (fun j (S : Cloud d (2^(j:ℕ))) (q : Query d) => weightedPointwiseOracle b S esc q.1 q.2)
    (fun _ => measurable_weightedPointwiseOracle hd b esc)

def weightedDyadicInput (hd : 1≤d) {b esc : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1)
    (h : DyadicHidden d K) : Input d d 1 esc := weightedUnitInput hd (by positivity) h.2 he hb hb1

theorem weightedDyadicInput_mem (hd : 1≤d) {b esc : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1)
    (h : DyadicHidden d K) : weightedDyadicInput hd he hb hb1 h ∈allTimePointwiseClass d d 1 esc :=
  weightedUnitInput_pointwise hd (by positivity) h.2 he hb hb1

theorem weighted_revelation_rate (hd : 1≤d) {b esc κ t : ℝ}
    (hb : 0<b) (hb1 : b≤1/2) (hκ : 0<κ) (ht : 0<t) (he : 0<esc) (he1 : esc≤1) (x : Euc d) :
    (dyadicHiddenLaw d (currentSizeCount d κ)).real
      {h | weightedDyadicOracle h b esc t x ≠referenceField d t x} ≤
      (1+1024*(Real.log 2+2)/κ)*Real.sqrt (currentScoreLog esc/d) := by
  let _ := isProbabilityMeasure_dyadicHiddenLaw hd (currentSizeCount_pos d κ)
  apply (measureReal_mono (show
    {h : DyadicHidden d (currentSizeCount d κ) | weightedDyadicOracle h b esc t x ≠referenceField d t x} ⊆
    {h | dyadicHiddenOracle h esc t x ≠referenceField d t x} from ?_)).trans
    (current_hidden_revelation_rate hd hκ ht he he1 x)
  intro h hh
  exact weighted_disagreement_subset hd (by positivity) h.2 hb hb1 ht he x hh

theorem weighted_private_mass (hd : 1≤d) {b : ℝ} (hb : 0≤b) (hb1 : b≤1)
    (h : DyadicHidden d K) :
    ENNReal.ofReal ((1-Real.exp (-recognitionMissRate*d))*b)≤
      smoothed (weightedCloudPrior b h.2) 1 (dyadicPrivateSet h) := by
  let n := 2^(h.1:ℕ)
  have hn : 0<n := by dsimp only [n]; positivity
  let a : Fin n → ℝ := fun _ => b*(n:ℝ)⁻¹
  have ha : ∀ i, 0≤a i := fun _ => by dsimp only [a]; positivity
  have hsum : ∑ i, a i=b := by
    unfold a
    rw [← Finset.mul_sum,SquareRoot.sum_empiricalWeight hn,mul_one]
  have hsub : (∑ i,ENNReal.ofReal (a i) • Measure.dirac (h.2 i:Euc d))≤weightedCloudPrior b h.2 := by
    simp only [a,ENNReal.ofReal_mul hb,mul_smul]
    rw [← Finset.smul_sum]
    change ENNReal.ofReal b • empiricalPrior h.2≤weightedCloudPrior b h.2
    exact Measure.le_add_left le_rfl
  let _ := weightedCloud_probability hd hn h.2 hb hb1
  have hh := raw_private_mass_sharp h.2 a ha (weightedCloudPrior b h.2) hsub
  rw [hsum] at hh
  have he : dyadicPrivateSet h=rawRecognition (fun i => (h.2 i:Euc d)) := by
    ext x
    change (undilate 1 x∈rawRecognition (fun i => (h.2 i:Euc d)))↔_
    simp only [undilate,Real.sqrt_one,inv_one,one_smul]
  rwa [he]

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
