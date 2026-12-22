import SqrtDiffusion.CurrentMatching.ExactNativeKernels

/-! The measurable affine oracle extension agrees with the genuine
same-parameter product score at every legal positive-time query. -/
noncomputable section
open MeasureTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203
variable {M n J : ℕ} [NeZero J]

def oracle (zPlus zMinus : Fin M → Euc n) (B : ℝ) (u : Euc M) :
    PositiveQuery (dim n J) → Euc (dim n J) := (scoreImplementation zPlus zMinus B J).field u

theorem measurable_oracle (zPlus zMinus : Fin M → Euc n) (B : ℝ) (u : Euc M) :
    Measurable (oracle (J:=J) zPlus zMinus B u) := measurable_scalarOracle_field _ u

theorem oracle_actual (hM : 0<M) {B R : ℝ} (hB : 0<B) (u : Euc M) (hu : ∀ i, |u i|≤B)
    (zPlus zMinus : Fin M → Euc n) (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤R^2) :
    oracle (J:=J) zPlus zMinus B u = fun q => exactScore
      (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.val.1 q.val.2 :=
  funext (scoreImplementation_field hM hB u hu zPlus zMinus hZ J)

end SqrtDiffusion.CurrentMatching.ExactProduct
