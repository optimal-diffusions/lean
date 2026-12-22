import DiffusionLower.CurrentManuscript.WrappedReflection
import DiffusionLower.CurrentManuscript.LikelihoodDyadicSum

/-! Sharp dyadic probability sums for the actual periodic empirical density and gradient. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff

theorem wrapped_gradient_off_window_sum {m N : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc m) {D ξ w : ℝ} (hD : 0<D) (hξ : 0<ξ) (hw : 0≤w)
    (indices : Finset ℕ) (hindices : indices⊆Finset.range N)
    (hout : ∀j∈indices,2*w < |log (ξ/D)+j*log 2-informationMean
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedWordReal ell s p)|) :
    let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let W := wrappedWordReal ell s p
    let g := wrappedLogGradient ell s p
    let C := wrappedLogGradientUpper m ell s
    let a := ((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0)
    (∑j∈indices,(iidLaw μ (2^j)).real {X | 2<likelihoodAverage W (2^j) X ∨ ξ<‖weightedAverage W g (2^j) X‖})≤
      (2*D/ξ+ξ/D+4*C^2/(D*ξ))*(8*exp (-w^2/(2*(m:ℝ)*a))+4*exp (-w/2)) := by
  intro μ W g C a
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let ν := weightedLaw μ W
  let _ : IsProbabilityMeasure ν := weightedLaw_isProbabilityMeasure μ (wrapped_word_integrable hL hs p)
    (fun u => (wrappedWordReal_pos hL hs p u).le) (wrappedWordReal_phase_mean hL hs p)
  have hsum := likelihood_joint_dyadic_sum μ W g (wrappedWordReal_measurable ell s p)
    (wrappedWordReal_pos hL hs p) (wrapped_word_integrable hL hs p) (wrappedWordReal_phase_mean hL hs p)
    (wrappedLogGradient_measurable ell s p) C (wrappedLogGradientUpper_nonneg (m:=m) hL hs)
    (wrappedLogGradient_norm_le hL hs p) (fun A hA => wrapped_gradient_truncated_mean_zero hL hs p A hA)
    hD hξ hw indices hindices hout
  have hTail : ν.real {u | w < |log (W u)-informationMean μ W|}≤2*exp (-w^2/(2*(m:ℝ)*a)) := by
    apply (measureReal_mono (μ:=ν) (s₂:={u | w≤|log (W u)-informationMean μ W|}) (fun u h =>
      (show w < |log (W u)-informationMean μ W| from h).le)).trans
    exact wrapped_word_information_two_sided hL hs p hw
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
  nlinarith

end DiffusionLower.CurrentManuscript
