import DiffusionLower.CurrentManuscript.DenseInputs
import DiffusionLower.CurrentManuscript.Inputs
import DiffusionLower.CurrentManuscript.Dilation
import DiffusionLower.Main.RevisedPadding

/-! Actual hard inputs retain their literal ball support under physical dilation. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open RevisedPadding Revision20261203

theorem currentCodebookInput_fitsBall {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : SquareRoot.Revised.Cloud d n) {esc : ℝ} (he : 0 < esc) :
    fitsBall (currentCodebookInput hd hn S he) := by
  change ∀ᵐ y ∂SquareRoot.Revised.mixturePrior S, ‖y‖ ≤ Real.sqrt (1*(d:ℝ))
  simpa only [one_mul] using SquareRoot.Revised.ae_norm_mixturePrior_le S

theorem currentDenseInput_fitsBall {d : ℕ} (hd : 4 ≤ d)
    (hD : 8*Real.log 2 ≤ Dense.Revised.κ*(d:ℝ))
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ 1)
    (C : Dense.Revised.Book d (Dense.Revised.cloudCount Dense.Revised.κ d))
    {β K A esc : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(Dense.Revised.cloudCount Dense.Revised.κ d:ℝ)/4) ≤ β)
    (hK : 1 ≤ K) (hA : Dense.Revised.A₀ ≤ A)
    (hScore : 17*A*β^2*K/d ≤ esc^2) :
    fitsBall (currentDenseInput hd hD hdecay C hβ hβ' hβ0 hK hA hScore) := by
  change ∀ᵐ y ∂Dense.Revised.prior C β, ‖y‖ ≤ Real.sqrt (1*(d:ℝ))
  simpa only [one_mul] using Dense.Revised.ae_norm_prior_le C β

theorem unitDilationInput_fitsBall {d : ℕ} (hd : 1 ≤ d) {δ esc : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (I : Input d d 1 esc) (hI : fitsBall I) :
    fitsBall (unitDilationInput hd hδ hδ1 I) := by
  change ∀ᵐ y ∂Cloud.dilate (Real.sqrt δ) I.prior, ‖y‖ ≤ Real.sqrt (δ*(d:ℝ))
  rw [Real.sqrt_mul hδ.le]
  unfold Cloud.dilate
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [hI] with y hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg δ)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg δ)
  simpa only [one_mul] using hy

theorem physicalCurrentCodebookInput_fitsBall {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : SquareRoot.Revised.Cloud d n) {δ esc : ℝ} (he : 0 < esc)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    fitsBall (unitDilationInput hd hδ hδ1 (currentCodebookInput hd hn S he)) :=
  unitDilationInput_fitsBall hd hδ hδ1 _ (currentCodebookInput_fitsBall hd hn S he)

end DiffusionLower.CurrentManuscript
