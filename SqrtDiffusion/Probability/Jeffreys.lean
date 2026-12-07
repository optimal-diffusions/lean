import SqrtDiffusion.Probability.EntropyDistance
import SqrtDiffusion.Probability.CovarianceComparison

/-!
# Jeffreys sum convention and fixed-carrier mean comparison

This is exactly Mathlib KL(P,Q) + KL(Q,P), with extended values retained.
The manuscript uses the sum, not the average, convention. Finite casts carry
an explicit guard. Map/kernel contraction reuses Mathlib KL data processing.
The covariance-budget handoff keeps divergence on the original carrier.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion
variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- The manuscript uses the sum convention for Jeffreys divergence. -/
noncomputable def jeffreysDiv (P Q : Measure Ω) : ℝ≥0∞ := klDiv P Q + klDiv Q P

theorem jeffreysDiv_comm (P Q : Measure Ω) : jeffreysDiv P Q = jeffreysDiv Q P := by
  exact add_comm _ _

@[simp]
theorem jeffreysDiv_self (P : Measure Ω) [SigmaFinite P] : jeffreysDiv P P = 0 := by
  simp [jeffreysDiv]

theorem jeffreysDiv_ne_top_iff (P Q : Measure Ω) :
    jeffreysDiv P Q ≠ ∞ ↔ klDiv P Q ≠ ∞ ∧ klDiv Q P ≠ ∞ := by
  simp [jeffreysDiv]

theorem klDiv_le_jeffreysDiv (P Q : Measure Ω) : klDiv P Q ≤ jeffreysDiv P Q :=
  le_add_of_nonneg_right zero_le

theorem ofReal_squaredHellinger_le_jeffreysDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (squaredHellinger P Q) ≤ jeffreysDiv P Q :=
  (ofReal_squaredHellinger_le_klDiv P Q).trans (klDiv_le_jeffreysDiv P Q)

theorem squaredHellinger_le_of_jeffreysDiv_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) (hε : 0 ≤ ε)
    (hJ : jeffreysDiv P Q ≤ ENNReal.ofReal ε) : squaredHellinger P Q ≤ ε := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ofReal_squaredHellinger_le_jeffreysDiv P Q).trans hJ)
  simpa only [ENNReal.toReal_ofReal (squaredHellinger_nonneg P Q), ENNReal.toReal_ofReal hε] using h

theorem jeffreysDiv_map_le (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (g : Ω → β) (hg : Measurable g) :
    jeffreysDiv (P.map g) (Q.map g) ≤ jeffreysDiv P Q :=
  add_le_add (klDiv_map_le P Q hg) (klDiv_map_le Q P hg)

theorem jeffreysDiv_comp_le (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (K : Kernel Ω β) [IsMarkovKernel K] :
    jeffreysDiv (K ∘ₘ P) (K ∘ₘ Q) ≤ jeffreysDiv P Q :=
  add_le_add (klDiv_comp_right_le P Q K) (klDiv_comp_right_le Q P K)

/-- The finite-Jeffreys mean-log-likelihood identity, without an implicit infinity-to-real cast. -/
theorem toReal_jeffreysDiv_eq_integral_llr_sub (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hJ : jeffreysDiv P Q ≠ ∞) :
    (jeffreysDiv P Q).toReal = (∫ x, llr P Q x ∂P) - ∫ x, llr P Q x ∂Q := by
  obtain ⟨hPQfin, hQPfin⟩ := (jeffreysDiv_ne_top_iff P Q).mp hJ
  obtain ⟨hPQ, hiP⟩ := klDiv_ne_top_iff.mp hPQfin
  obtain ⟨hQP, hiQ⟩ := klDiv_ne_top_iff.mp hQPfin
  have hneg : (∫ x, llr P Q x ∂Q) = -(∫ x, llr Q P x ∂Q) := by
    calc
      _ = ∫ x, -llr Q P x ∂Q := integral_congr_ae (neg_llr hQP).symm
      _ = _ := integral_neg _
  rw [jeffreysDiv, ENNReal.toReal_add hPQfin hQPfin, toReal_klDiv hPQ hiP,
    toReal_klDiv hQP hiQ, hneg]
  simp only [probReal_univ]
  ring

/-- Direct handoff from a small Jeffreys budget to the covariance-controlled mean displacement. -/
theorem mean_norm_sub_sq_le_four_jeffreys_budget_mul_covarianceBilin_map_norm_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hf : Measurable f) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ (1 / 2 : ℝ))
    (hJ : jeffreysDiv P Q ≤ ENNReal.ofReal ε) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ^ 2 ≤ 4 * ε *
      (‖covarianceBilin (P.map f)‖ + ‖covarianceBilin (Q.map f)‖) := by
  have hH := squaredHellinger_le_of_jeffreysDiv_le P Q ε hε hJ
  have h := mean_norm_sub_sq_le_four_hellinger_mul_covarianceBilin_map_norm_add
    P Q f hf hfP hfQ (hH.trans hsmall)
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
    (add_nonneg (norm_nonneg (covarianceBilin (P.map f)))
      (norm_nonneg (covarianceBilin (Q.map f))))
end SqrtDiffusion
