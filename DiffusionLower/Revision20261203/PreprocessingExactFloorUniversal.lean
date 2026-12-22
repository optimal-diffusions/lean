import DiffusionLower.Revision20261203.PreprocessingExactFloorOriginalProtocol
import DiffusionLower.Revision20261203.PreprocessingExactFloorLargeDimension

/-! The exact-score absolute fresh-query floor in the original model,
for all sufficiently large ambient dimensions and both ordinary
conditional risk metrics. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000
variable {d N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem exactScoreFloor_large_dimension_exponential (d : ℕ) {B : ℝ} (hB : 0<B)
    (hd : 1≤d) (h : 17179869184*(B+1)≤(d:ℝ)) :
    65536*(B+1)*((d:ℝ)+1)≤exp ((d:ℝ)/256) := by
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have H := pow_div_factorial_le_exp ((d:ℝ)/256) (by positivity) 2
  norm_num at H
  have H1 : (d:ℝ)+1≤2*(d:ℝ) := by linarith only [hdR]
  have H2 := mul_le_mul_of_nonneg_left H1 (show 0≤65536*(B+1) by positivity)
  have H3 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)
  exact (show 65536*(B+1)*((d:ℝ)+1)≤((d:ℝ)/256)^2/2 by
    nlinarith only [H2,H3]).trans H

theorem ambientConditionalLoss_TV_le_H
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] {δ esc : ℝ}
    (I : Input d d δ esc) (p : PairData d N × Ω) :
    ambientConditionalLoss false A F fresh I p≤ambientConditionalLoss true A F fresh I p := by
  let K := ambientConditionalOutputKernel A F fresh I.field I.field_ok.1
  let _ : IsMarkovKernel K := ambientConditionalOutputKernel_markov A F fresh _ _
  exact totalVariationDistance_le_sqrt_squaredHellinger I.target (K p)

/-- Both the upper data budget exponent and the fresh floor are
absolute; no dimension or smoothing dependence is hidden in q. -/
theorem original_exact_score_universal_fresh_floor :
    ∃ d₀ : ℕ, ∃ c a : ℝ, 0<c ∧ 0<a ∧ ∀ (d N : ℕ) (_hd : d₀≤d)
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
      (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
      (useH : Bool) (δ esc : ℝ) (_hδ : 0<δ) (_hδ1 : δ≤1) (P q : ℝ≥0∞)
      (_hBudget : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp ((d:ℝ)/256))),
      (∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
        (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P) →
      (∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
        (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q) →
      (∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
        (∫ p, ambientConditionalLoss useH A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤a) →
      ENNReal.ofReal c≤q := by
  obtain ⟨B,hB,hBox⟩ := exists_gaussian_box_half_exponent
  obtain ⟨n,hn⟩ := exists_nat_gt (max (128:ℝ) (17179869184*(B+1)))
  let c := 1/(1024*B)
  let a := 1/(2048*B)
  have hc : 0<c := by unfold c; positivity
  have ha : 0<a := by unfold a; positivity
  refine ⟨n,c,a,hc,ha,?_⟩
  intro d N hd A F kind offline fresh hOffProb hFreshProb useH δ esc hδ hδ1 P q hBudget
    hOff hOn hAcc
  have hNat : (n:ℝ)≤d := by exact_mod_cast hd
  have h128 : (128:ℝ)≤d := (le_max_left _ _).trans (hn.le.trans hNat)
  have hd₁ : 1≤d := by exact_mod_cast (show (1:ℝ)≤d by linarith only [h128])
  have hLarge : 17179869184*(B+1)≤(d:ℝ) := (le_max_right _ _).trans (hn.le.trans hNat)
  have hE := exactScoreFloor_large_dimension_exponential d hB hd₁ hLarge
  let M := exactScoreFloorFamilySize d
  have H := exactScoreFamily_concrete_scales hB h128 hE hBudget
  dsimp only at H
  obtain ⟨hM,hN,hJ,hPack,hDecode,hPaid⟩ := H
  have hDebits : ENNReal.ofReal a+P/(exactScoreOfflineCap M d:ℝ≥0∞)≤ENNReal.ofReal c := by
    refine (add_le_add le_rfl hPaid).trans_eq ?_
    rw [← ENNReal.ofReal_add ha.le ha.le]
    congr 1
    unfold a c
    ring
  have TV (I : Input d d δ esc) (hI : I∈revisedBothScoresClass d d δ esc 3072) :
      (∫ p, ambientConditionalLoss false A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤a := by
    cases useH
    · exact hAcc I hI
    · let ν := originalTrainingLaw (N:=N) kind δ I.prior offline
      have h1 := ambientConditionalLoss_integrable false A F fresh I ν
      have h2 := ambientConditionalLoss_integrable true A F fresh I ν
      exact (integral_mono h1 h2 (ambientConditionalLoss_TV_le_H A F fresh I)).trans (hAcc I hI)
  exact original_exact_score_floor_fresh_cost A F kind offline fresh hδ hδ1 hd₁ hB hM (hBox M)
    hPack hN hJ ha.le hDecode hDebits hOff hOn TV

end
end DiffusionLower.Revision20261203
