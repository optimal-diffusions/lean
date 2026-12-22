import SqrtDiffusion.CurrentMatching.ExactInputClasses
import SqrtDiffusion.CurrentMatching.IntrinsicPromises

/-! The exact repeated witnesses fit the literal radius sqrt(delta d),
so padding retains the current all-time promises without an extra assumption. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript RevisedPadding
variable {M n J : ℕ} [NeZero J] {B δ esc : ℝ}

theorem exactInput_fitsBall (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n) (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    fitsBall (exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu) := by
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  have hs := repeated_prior_norm_sq (J:=J) hM hB hδ zPlus zMinus hNorm u hu
  change ∀ᵐ x ∂prior (signedPairPrior zPlus zMinus B u.ofLp) J, ‖x‖≤Real.sqrt (δ*dim n J)
  filter_upwards [hs] with x hx
  nlinarith [Real.sq_sqrt (by positivity : 0≤δ*dim n J),Real.sqrt_nonneg (δ*dim n J),norm_nonneg x]

end SqrtDiffusion.CurrentMatching.ExactProduct
