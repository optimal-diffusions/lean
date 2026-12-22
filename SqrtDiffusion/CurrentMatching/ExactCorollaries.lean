import SqrtDiffusion.CurrentMatching.ExactPublicFloor

/-! Broader score-class floors follow from the exact-score theorem by
class inclusion, preserving the identical public policy and chosen set S. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactModel
open DiffusionLower DiffusionLower.CurrentManuscript Preprocessing

theorem exists_public_allTimeBoth_floor :
    ∃ cpre : ℝ, 0<cpre ∧ ∃ dex : ℕ, ∀ {d N : ℕ}, dex≤d → (N:ℝ)≤Real.exp (cpre*d) →
      ∀ {δ esc C : ℝ}, 0<δ → δ≤1 → 1≤C →
      ∀ (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      allTimeBothScoresClass d d δ esc C ⊆ S →
      (∀ I∈S, publicTerminates A I) →
      (∀ I∈S, publicConditionalLoss false A I≤(49:ℝ)/100) →
      ENNReal.ofReal ((1:ℝ)/8)≤publicFreshCountOn A S := by
  obtain ⟨c,hc,dex,h⟩ := exists_public_exact_score_floor
  refine ⟨c,hc,dex,?_⟩
  intro d N hd hN δ esc C hδ hδ1 hC A S hClass hTerm hRisk
  exact h hd hN hδ hδ1 hC A S
    ((exactBothClass_subset_allTimeBoth d d δ esc C).trans hClass) hTerm hRisk

theorem exists_public_allTimeScore_floor :
    ∃ cpre : ℝ, 0<cpre ∧ ∃ dex : ℕ, ∀ {d N : ℕ}, dex≤d → (N:ℝ)≤Real.exp (cpre*d) →
      ∀ {δ esc : ℝ}, 0<δ → δ≤1 →
      ∀ (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      allTimeScoreClass d d δ esc ⊆ S →
      (∀ I∈S, publicTerminates A I) →
      (∀ I∈S, publicConditionalLoss false A I≤(49:ℝ)/100) →
      ENNReal.ofReal ((1:ℝ)/8)≤publicFreshCountOn A S := by
  obtain ⟨c,hc,dex,h⟩ := exists_public_allTimeBoth_floor
  refine ⟨c,hc,dex,?_⟩
  intro d N hd hN δ esc hδ hδ1 A S hClass hTerm hRisk
  exact h hd hN hδ hδ1 (C:=1) le_rfl A S
    ((allTimeBothScoresClass_subset d d δ esc 1).trans hClass) hTerm hRisk

end SqrtDiffusion.CurrentMatching.ExactModel
