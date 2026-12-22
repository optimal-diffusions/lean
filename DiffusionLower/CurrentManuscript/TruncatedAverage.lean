import DiffusionLower.SquareRoot.ImportanceCutoff

/-! The genuine iid vector Chebyshev step for the likelihood-truncated
average in Appendix O. Boundedness and measurability supply all integrability
and second moments; no fluctuation or probability estimate is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff

theorem iid_average_probability_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    (f : α → EuclideanSpace ℝ (Fin m)) (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C)
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hmean : ‖∫ y, f y ∂μ‖ ≤ r / 2) :
    (iidLaw μ n).real {X | r < ‖(n : ℝ)⁻¹ • ∑ i, f (X i)‖} ≤
      4 * (∫ y, ‖f y‖ ^ 2 ∂μ) / ((n : ℝ) * r ^ 2) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let dev := fun X : Fin n → α => (n : ℝ)⁻¹ • ∑ i, (f (X i) - ∫ y, f y ∂μ)
  have hfLp := Dense.bounded_vector_memLp_two μ hf C hC
  have hterms (i : Fin n) :
      MemLp (fun X : Fin n → α => f (X i) - ∫ y, f y ∂μ) 2 (iidLaw μ n) :=
    (hfLp.sub (memLp_const _)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hdevLp : MemLp dev 2 (iidLaw μ n) :=
    (memLp_finsetSum Finset.univ (fun i _ => hterms i)).const_smul ((n : ℝ)⁻¹)
  have henergy := Dense.independent_centered_sum_energy_le μ
    (F := fun _ : Fin n => f) (fun _ => hf) (fun _ => C) (fun _ => hC)
  have henergy' : (∫ X : Fin n → α, ‖∑ i, (f (X i) - ∫ y, f y ∂μ)‖ ^ 2
      ∂iidLaw μ n) ≤ (n : ℝ) * ∫ y, ‖f y‖ ^ 2 ∂μ := by
    simpa only [iidLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using henergy
  have hsecond : (∫ X, ‖dev X‖ ^ 2 ∂iidLaw μ n) ≤ (∫ y, ‖f y‖ ^ 2 ∂μ) / n := by
    simp only [dev, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hnR.le, mul_pow]
    rw [integral_const_mul]
    calc
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∫ y, ‖f y‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left henergy' (sq_nonneg _)
      _ = _ := by field_simp
  have hsubset : {X : Fin n → α | r < ‖(n : ℝ)⁻¹ • ∑ i, f (X i)‖} ⊆
      {X | (r / 2) ^ 2 ≤ ‖dev X‖ ^ 2} := by
    intro X hX
    have htri' : ‖(n : ℝ)⁻¹ • ∑ i, f (X i)‖ ≤ ‖dev X‖ + ‖∫ y, f y ∂μ‖ := by
      dsimp only [dev]
      rw [centered_average_eq μ f hn X]
      exact norm_le_norm_sub_add _ _
    change r < ‖(n : ℝ)⁻¹ • ∑ i, f (X i)‖ at hX
    have hh : r / 2 ≤ ‖dev X‖ := by linarith
    exact pow_le_pow_left₀ (by positivity) hh 2
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun X => sq_nonneg ‖dev X‖))
    (hdevLp.integrable_norm_pow (by norm_num)) ((r / 2) ^ 2)
  have hm : (iidLaw μ n).real {X | (r / 2) ^ 2 ≤ ‖dev X‖ ^ 2} * (r / 2) ^ 2 ≤
      (∫ y, ‖f y‖ ^ 2 ∂μ) / n := by
    calc
      _ = (r / 2) ^ 2 * (iidLaw μ n).real {X | (r / 2) ^ 2 ≤ ‖dev X‖ ^ 2} := mul_comm _ _
      _ ≤ _ := hmark.trans hsecond
  have hprob : (iidLaw μ n).real {X | r < ‖(n : ℝ)⁻¹ • ∑ i, f (X i)‖} ≤
      (iidLaw μ n).real {X | (r / 2) ^ 2 ≤ ‖dev X‖ ^ 2} := measureReal_mono hsubset
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) * r ^ 2)).2
  have hmul := mul_le_mul_of_nonneg_right hprob (sq_nonneg (r / 2))
  have hh := hmul.trans hm
  have hh' := (le_div_iff₀ hnR).1 hh
  nlinarith

end DiffusionLower.CurrentManuscript
