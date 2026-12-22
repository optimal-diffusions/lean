import SqrtDiffusion.CurrentMatching.Picard.Initial

/-! Compare the literal initial set to the larger retained working gate
used in the calibrated CurrentUpper theorem. The good-point predicate itself
is exactly the same exp(16D) predicate. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem initialSet_subset_calibrated_workingSet (s : ℝ) {D L : ℝ} (hD : 0≤D) (hL : 0≤L) :
    initialSet prior s D 128 L⊆picardSourceStartingSet prior s ((16+1)*(4*D)) ((32*(16+1))*L) := by
  intro z hz
  exact ⟨hz.2.trans (Real.exp_le_exp.mpr (by nlinarith)),hz.1.trans (by nlinarith)⟩

end SqrtDiffusion.CurrentMatching.Picard
