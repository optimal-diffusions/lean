import SqrtDiffusion.Posterior.TwoPointHellinger

/-! # Hellinger-based normalization of the actual two-point interpolation -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {κ Ω : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace Ω] {μ : Measure Ω}

theorem twoPointComparisonConstant_nonneg (K : ℝ) (hK : 0 ≤ K) :
    0 ≤ twoPointComparisonConstant K := by unfold twoPointComparisonConstant; positivity

theorem norm_twoPointPartition_sub_one_le_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (ε : ℝ)
    (hH : ∀ i j, SqrtDiffusion.squaredHellinger (P i) (P j) ≤ ε)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) :
    ‖twoPointPartition μ w ψ - 1‖ ≤
      (twoPointComparisonConstant K + 1) * (Fintype.card κ : ℝ) ^ 2 * Real.sqrt ε := by
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_normCoefficientCap w hw K hK)
  have hC := twoPointComparisonConstant_nonneg K hK0
  have hn : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
  have hδ := twoPoint_overlap_deficit_le_card_mul_sqrt P ψ hψmeas hψ hpos hmass hP ε hH
  calc
    _ ≤ (twoPointComparisonConstant K * Fintype.card κ + 1) *
        (1 - ∫ x, twoPointMinimum ψ x ∂μ) :=
      norm_twoPointPartition_sub_one_le w ψ hw hre hψmeas hψ hpos hmass K hK
    _ ≤ (twoPointComparisonConstant K * Fintype.card κ + 1) *
        (Fintype.card κ * Real.sqrt ε) := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ ≤ _ := by
      have hpoly : (twoPointComparisonConstant K * Fintype.card κ + 1) * Fintype.card κ ≤
          (twoPointComparisonConstant K + 1) * (Fintype.card κ : ℝ) ^ 2 := by nlinarith
      convert mul_le_mul_of_nonneg_right hpoly (Real.sqrt_nonneg ε) using 1; ring

theorem twoPointPartition_norm_ge_half_of_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (ε : ℝ)
    (hH : ∀ i j, SqrtDiffusion.squaredHellinger (P i) (P j) ≤ ε)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K)
    (hsmall : (twoPointComparisonConstant K + 1) * (Fintype.card κ : ℝ) ^ 2 * Real.sqrt ε ≤ 1 / 2) :
    1 / 2 ≤ ‖twoPointPartition μ w ψ‖ := by
  have h := (norm_twoPointPartition_sub_one_le_hellinger P ψ hψmeas hψ hpos hmass hP ε hH w hw hre K hK).trans hsmall
  have ht := norm_sub_le (twoPointPartition μ w ψ) (twoPointPartition μ w ψ - 1)
  simp only [sub_sub_cancel, norm_one] at ht
  linarith

/-- Actual normalization and domination follow from the pairwise Hellinger hypotheses. -/
theorem twoPointNormalizedDensity_control_of_hellinger
    (P : κ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : κ → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (ε : ℝ)
    (hH : ∀ i j, SqrtDiffusion.squaredHellinger (P i) (P j) ≤ ε)
    (w : κ → ℂ) (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K)
    (hsmall : (twoPointComparisonConstant K + 1) * (Fintype.card κ : ℝ) ^ 2 * Real.sqrt ε ≤ 1 / 2) :
    twoPointPartition μ w ψ ≠ 0 ∧
      Integrable (twoPointNormalizedDensity μ w ψ) μ ∧
      (∫ x, twoPointNormalizedDensity μ w ψ x ∂μ) = 1 ∧
      (∀ x, ‖twoPointNormalizedDensity μ w ψ x‖ ≤ 2 * ∑ i, (w i).re * ψ i x) ∧
      (∫ x, ‖twoPointNormalizedDensity μ w ψ x‖ ∂μ) ≤ 2 := by
  have hZ := twoPointPartition_norm_ge_half_of_hellinger P ψ hψmeas hψ hpos hmass hP ε hH w hw hre K hK hsmall
  have hZne : twoPointPartition μ w ψ ≠ 0 := by intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  exact ⟨hZne, integrable_twoPointNormalizedDensity w ψ hw hre hψmeas hψ hpos,
    integral_twoPointNormalizedDensity_eq_one w ψ hZne,
    twoPointNormalizedDensity_norm_domination w ψ hw hre hpos hZ,
    integral_norm_twoPointNormalizedDensity_le_two w ψ hw hre hψmeas hψ hpos hmass hZ⟩

end SqrtDiffusion.Posterior
