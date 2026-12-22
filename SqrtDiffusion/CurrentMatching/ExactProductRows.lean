import SqrtDiffusion.CurrentMatching.ExactProductJoin
import DiffusionLower.Revision20261203.PreprocessingScoreRows
import DiffusionLower.Revision20261203.PreprocessingTrainingRows

/-! Every exact score of the actual same-parameter repeated prior is
computed from J(n+1) affine scalar measurements of the original latent. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203
variable {M n : ℕ}

theorem signed_prior_norm_sq (hM : 0 < M) {B R : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc n)
    (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2 ≤ R^2) :
    ∀ᵐ x ∂signedPairPrior zPlus zMinus B u.ofLp, ‖x‖^2 ≤ R^2 := by
  rw [← signedTrainingLaw_physical hM hB u hu]
  rw [ae_map_iff (signedLabeledCenter_measurable _ _).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  exact Filter.Eventually.of_forall hZ

def blockQuery (J : ℕ) (q : Query (dim n J)) (j : Fin J) : Query n := (q.1,blocks n J q.2 j)

theorem measurable_blockQuery (J : ℕ) (j : Fin J) :
    Measurable (fun q : Query (dim n J) => blockQuery J q j) :=
  measurable_fst.prodMk (((measurable_pi_apply j).comp (measurable_blocks n J)).comp measurable_snd)

def scoreRow (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ)
    (q : Query (dim n J)) (i : Fin J × Option (Fin n)) : Euc M :=
  signedPairScoreRow zPlus zMinus B (blockQuery J q i.1) i.2

theorem measurable_scoreRow (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ)
    (i : Fin J × Option (Fin n)) : Measurable (fun q => scoreRow zPlus zMinus B J q i) :=
  (signedPairScoreRow_measurable zPlus zMinus B i.2).comp (measurable_blockQuery J i.1)

def scorePostprocess (zPlus zMinus : Fin M → Euc n) (J : ℕ)
    (q : Query (dim n J)) (y : (Fin J × Option (Fin n)) → ℝ) : Euc (dim n J) :=
  join n J (fun j => signedPairScorePostprocess zPlus zMinus (blockQuery J q j) (fun i => y (j,i)))

theorem measurable_scorePostprocess (zPlus zMinus : Fin M → Euc n) (J : ℕ) :
    Measurable (fun p : Query (dim n J) × ((Fin J × Option (Fin n)) → ℝ) => scorePostprocess zPlus zMinus J p.1 p.2) := by
  apply (measurable_join n J).comp
  apply Measurable.of_eval
  intro j
  have hy : Measurable (fun p : Query (dim n J) × ((Fin J × Option (Fin n)) → ℝ) =>
      fun i : Option (Fin n) => p.2 (j,i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (j,i)).comp measurable_snd
  exact (signedPairScorePostprocess_measurable zPlus zMinus).comp
    (((measurable_blockQuery J j).comp measurable_fst).prodMk hy)

theorem scoreRows_exact (hM : 0 < M) {B R : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc n)
    (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2 ≤ R^2)
    (J : ℕ) (q : Query (dim n J)) (hq : 0<q.1) :
    scorePostprocess zPlus zMinus J q (fun i => ⟪scoreRow zPlus zMinus B J q i,u⟫) =
      exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.1 q.2 := by
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  rw [score_join _ (signed_prior_norm_sq hM hB u hu zPlus zMinus hZ) J hq]
  unfold scorePostprocess
  congr 1
  funext j
  exact signedPairScoreRows_exact hM zPlus zMinus hB (blockQuery J q j) hq u hu

theorem score_row_card (n J : ℕ) :
    Fintype.card (Fin J × Option (Fin n)) = J*(n+1) := by simp

end SqrtDiffusion.CurrentMatching.ExactProduct
