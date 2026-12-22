import DiffusionLower.CurrentManuscript.PreprocessingDenseRate

/-! Every sufficiently large ambient dimension admits the balanced labeled construction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem current_dense_original_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 256≤d₀ ∧ 0<cpre ∧ 0<c ∧ 258≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
        (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
        (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
        {δ esc eps : ℝ}, 0<δ → δ≤1 → 0<eps → eps≤1/10 →
        (∀ o s, A.queryCount o s=(N:ℝ≥0∞)) →
        ∀ (S : Set (Input d d δ esc)) (q : ℝ≥0∞),
        allTimeBothScoresClass d d δ esc C ⊆ S →
        (∀ I∈S, (∫⁻ p, originalFreshCost A F I.positiveOracle p
          ∂(originalTrainingLaw (N:=N) .clean δ I.prior offline).prod fresh)≤q) →
        (∀ I∈S, (∫ p, ambientConditionalLoss true A F fresh I p
          ∂originalTrainingLaw (N:=N) .clean δ I.prior offline)≤eps) →
        ENNReal.ofReal (c*max 1 ((d:ℝ)*esc^2/eps^2))≤q := by
  obtain ⟨m₀,cpre,c,C,hm₀,hpre,hc,hC,h⟩ := current_dense_original_rate_balanced
  refine ⟨2*m₀,cpre,c,C,by omega,hpre,hc,hC,?_⟩
  intro d N hd hN Ω Λ T _ _ _ A F offline fresh _ _ δ esc eps hδ hδ1 heps heps1 hExact S q hClass hCost hRisk
  obtain ⟨m,r,heq,hMr,hRm,hm⟩ : ∃ m r : ℕ, d=r+m ∧ m≤r ∧ r≤m+1 ∧ m₀≤m := by
    refine ⟨d/2,d-d/2,?_,?_,?_,?_⟩ <;> omega
  subst d
  exact h m r N hm hMr hRm hN A F offline fresh hδ hδ1 heps heps1 hExact S q hClass hCost hRisk

end DiffusionLower.CurrentManuscript
