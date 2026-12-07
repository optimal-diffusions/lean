import SqrtDiffusion.Probability.RareMixture
import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Entropy-to-distance comparison

Source preliminaries, main_upper_v2.tex lines 456–475: TV ≤ H and H² ≤ KL
for probability laws, with unhalved Hellinger. Reuse Mathlib's extended-valued
KL. The unrestricted statements retain infinity; real-valued KL statements
carry an explicit finite guard. No mutual absolute continuity is assumed.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem squaredHellinger_le_toReal_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hKL : klDiv P Q ≠ ∞) :
    squaredHellinger P Q ≤ (klDiv P Q).toReal := by
  obtain ⟨hPQ, hi⟩ := klDiv_ne_top_iff.mp hKL
  have hr : Integrable (sqrtDensity Q P) P := (memLp_sqrtDensity Q P).integrable one_le_two
  have hf : Integrable (fun x ↦ 2 * (1 - sqrtDensity Q P x)) P :=
    ((integrable_const 1).sub hr).const_mul 2
  have hpoint : (fun x ↦ 2 * (1 - sqrtDensity Q P x)) ≤ᵐ[P] llr P Q := by
    filter_upwards [llr_eq_neg_log_rnDeriv P Q hPQ, Measure.rnDeriv_pos' hPQ,
      Measure.rnDeriv_lt_top Q P] with x hx hp ht
    have hpos : 0 < (Q.rnDeriv P x).toReal := ENNReal.toReal_pos hp.ne' ht.ne
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    rw [Real.log_sqrt hpos.le] at hlog
    rw [hx]
    dsimp [sqrtDensity]
    linarith
  calc
    squaredHellinger P Q = ∫ x, 2 * (1 - sqrtDensity Q P x) ∂P := by
      rw [integral_const_mul, integral_sub (integrable_const 1) hr,
        squaredHellinger_eq_two_sub_integral_sqrtDensity]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    _ ≤ ∫ x, llr P Q x ∂P := integral_mono_ae hf hi hpoint
    _ = (klDiv P Q).toReal := by
      simp only [toReal_klDiv hPQ hi, probReal_univ, add_sub_cancel_right]

/-- Extended-valued Hellinger-to-KL comparison, including infinite KL. -/
theorem ofReal_squaredHellinger_le_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (squaredHellinger P Q) ≤ klDiv P Q := by
  by_cases hKL : klDiv P Q = ∞
  · simp [hKL]
  · rw [← ENNReal.ofReal_toReal hKL]
    exact ENNReal.ofReal_le_ofReal (squaredHellinger_le_toReal_klDiv P Q hKL)

theorem totalVariationDistance_le_sqrt_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hKL : klDiv P Q ≠ ∞) :
    totalVariationDistance P Q ≤ Real.sqrt (klDiv P Q).toReal :=
  (totalVariationDistance_le_sqrt_squaredHellinger P Q).trans
    (Real.sqrt_le_sqrt (squaredHellinger_le_toReal_klDiv P Q hKL))

/-- A squared-TV bound that remains meaningful when KL is infinite. -/
theorem ofReal_totalVariationDistance_sq_le_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (totalVariationDistance P Q ^ 2) ≤ klDiv P Q := by
  have h := totalVariationDistance_le_sqrt_squaredHellinger P Q
  have hTV := totalVariationDistance_nonneg P Q
  have hsq := Real.sq_sqrt (squaredHellinger_nonneg P Q)
  have hsqrt := Real.sqrt_nonneg (squaredHellinger P Q)
  exact (ENNReal.ofReal_le_ofReal (by nlinarith : totalVariationDistance P Q ^ 2 ≤
    squaredHellinger P Q)).trans (ofReal_squaredHellinger_le_klDiv P Q)

/-- A finite real error budget gives an immediately usable terminal-TV bound. -/
theorem totalVariationDistance_le_sqrt_of_klDiv_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ε : ℝ) (hε : 0 ≤ ε)
    (hKL : klDiv P Q ≤ ENNReal.ofReal ε) :
    totalVariationDistance P Q ≤ Real.sqrt ε := by
  have hfin : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
  rw [ENNReal.toReal_ofReal hε] at hreal
  exact (totalVariationDistance_le_sqrt_klDiv P Q hfin).trans (Real.sqrt_le_sqrt hreal)

/-- A Markov output kernel preserves the input KL budget before TV conversion.
Data processing is the existing Mathlib theorem, with no countability assumption. -/
theorem totalVariationDistance_comp_le_sqrt_of_klDiv_le
    {β : Type*} [MeasurableSpace β] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω β) [IsMarkovKernel K] (ε : ℝ) (hε : 0 ≤ ε)
    (hKL : klDiv P Q ≤ ENNReal.ofReal ε) :
    totalVariationDistance (K ∘ₘ P) (K ∘ₘ Q) ≤ Real.sqrt ε :=
  totalVariationDistance_le_sqrt_of_klDiv_le _ _ ε hε
    ((InformationTheory.klDiv_comp_right_le P Q K).trans hKL)

end SqrtDiffusion
