import SqrtDiffusion.CurrentMatching.ExactProductRows
import SqrtDiffusion.CurrentMatching.ExactLinearFinite
import DiffusionLower.Model.PositiveQueries

/-! The actual same-parameter product score is compiled at J(n+1)
scalar measurements per original adaptive positive-time request. -/
noncomputable section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
variable {M n : ℕ}

abbrev RowAlphabet (n J : ℕ) := Fin J × Option (Fin n)

def scoreImplementation (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ) [NeZero J] :
    ScalarOracle M (PositiveQuery (dim n J)) (Euc (dim n J)) (Fintype.card (RowAlphabet n J)-1) :=
  ofFinite (fun i q => scoreRow zPlus zMinus B J q.val i)
    (fun p => scorePostprocess zPlus zMinus J p.1.val p.2)
    (fun i => (measurable_scoreRow zPlus zMinus B J i).comp measurable_subtype_coe)
    ((measurable_scorePostprocess zPlus zMinus J).comp (measurable_subtype_coe.prodMap measurable_id))

theorem scoreImplementation_field (hM : 0 < M) {B R : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc n)
    (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2 ≤ R^2) (J : ℕ) [NeZero J]
    (q : PositiveQuery (dim n J)) :
    (scoreImplementation zPlus zMinus B J).field u q =
      exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.val.1 q.val.2 := by
  rw [scoreImplementation,ofFinite_field]
  exact scoreRows_exact hM hB u hu zPlus zMinus hZ J q.val q.property

theorem score_schedule_length (J N : ℕ) [NeZero J] {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (A : Algorithm Ω (PositiveQuery (dim n J)) (Euc (dim n J)) O)
    (zPlus zMinus : Fin M → Euc n) (B : ℝ) :
    (schedule A (scoreImplementation zPlus zMinus B J) N).length = J*(n+1)*N := by
  rw [scoreImplementation,ofFinite_schedule_length,score_row_card]

end SqrtDiffusion.CurrentMatching.ExactProduct
