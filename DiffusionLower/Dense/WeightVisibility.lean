import DiffusionLower.Dense.Construction
import DiffusionLower.Dense.Oracle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Likelihood contribution to dense-oracle visibility

Source: `main_lower.tex`, likelihood union bound in the proof of
`lem:dense-oracle`. The weighted geometric count is integrated under the
actual common word law; no conditioning on books is used.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace DiffusionLower.Dense

/-- Mean-one nonnegative likelihoods reveal a word with probability at most `2/K`.
The probability law is the literal product on all source word indices. -/
theorem likelihood_union_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ)
    {ell : α → ℝ} (hEll : Measurable ell) (hEll0 : ∀ y, 0 ≤ ell y)
    (hMean : ∫ y, ell y ∂μ = 1) {K : ℝ} (hK : 0 < K) :
    (Measure.pi (fun _ : WordIndex m => μ))
      {v | ∃ ij : WordIndex m, K < ell (v ij) / (cloudSize m ij.1 : ℝ)} ≤
      ENNReal.ofReal (2 / K) := by
  classical
  let P := Measure.pi (fun _ : WordIndex m => μ)
  let S (i : Fin m) : Set α := {y | K * (cloudSize m i : ℝ) < ell y}
  let T (ij : WordIndex m) : Set (WordIndex m → α) :=
    {v | K < ell (v ij) / (cloudSize m ij.1 : ℝ)}
  let count (y : α) : ℝ :=
    ∑ i : Fin m, if K * (cloudSize m i : ℝ) < ell y then (cloudSize m i : ℝ) else 0
  have hS (i : Fin m) : MeasurableSet (S i) := measurableSet_lt measurable_const hEll
  have hni (i : Fin m) : (0 : ℝ) < cloudSize m i := by
    exact_mod_cast cloudSize_pos m i
  have hpre (ij : WordIndex m) : T ij = (fun v => v ij) ⁻¹' S ij.1 := by
    ext v
    exact lt_div_iff₀ (hni ij.1)
  have hmeasure (ij : WordIndex m) : P.real (T ij) = μ.real (S ij.1) := by
    rw [hpre]
    exact (measurePreserving_eval (fun _ : WordIndex m => μ) ij).measureReal_preimage
      (hS ij.1).nullMeasurableSet
  have hind (i : Fin m) : Integrable ((S i).indicator (fun _ : α => (cloudSize m i : ℝ))) μ :=
    (integrable_const _).indicator (hS i)
  have hcount : count = fun y => ∑ i : Fin m,
      (S i).indicator (fun _ : α => (cloudSize m i : ℝ)) y := by
    funext y
    apply Finset.sum_congr rfl
    intro i _
    simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
  have hcountI : Integrable count μ := by
    rw [hcount]
    exact integrable_finsetSum _ (fun i _ => hind i)
  have hweighted : (∑ ij : WordIndex m, μ.real (S ij.1)) = ∫ y, count y ∂μ := by
    rw [hcount, integral_finsetSum _ (fun i _ => hind i), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_indicator_const _ (hS i), smul_eq_mul]
    ring
  have hcountle (y : α) : count y ≤ 2 * ell y / K := by
    unfold count
    rw [Fin.sum_univ_eq_sum_range
      (fun i => if K * (cloudSize m i : ℝ) < ell y then (cloudSize m i : ℝ) else 0)]
    exact threshold_word_count_le m m hK (hEll0 y)
  have hEllI : Integrable ell μ := integrable_of_integral_eq_one hMean
  have hbound : (∫ y, count y ∂μ) ≤ 2 / K := by
    calc
      _ ≤ ∫ y, 2 * ell y / K ∂μ :=
        integral_mono hcountI ((hEllI.const_mul 2).div_const K) hcountle
      _ = _ := by rw [integral_div, integral_const_mul, hMean, mul_one]
  have hreal : P.real {v | ∃ ij : WordIndex m,
      K < ell (v ij) / (cloudSize m ij.1 : ℝ)} ≤ 2 / K := by
    calc
      _ = P.real (⋃ ij : WordIndex m, T ij) := by congr 1; ext v; simp [T]
      _ ≤ ∑ ij : WordIndex m, P.real (T ij) := measureReal_iUnion_fintype_le _
      _ = ∑ ij : WordIndex m, μ.real (S ij.1) := by simp_rw [hmeasure]
      _ = ∫ y, count y ∂μ := hweighted
      _ ≤ _ := hbound
  change P _ ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal


/-- Actual physical likelihoods have mean one under the ball-valued word law. -/
theorem integral_likelihood_wordLaw_eq_one {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    (∫ y : Word m, gaussianKernel m t (x - (y : Euc m)) / referenceDensity m t x
      ∂wordLaw m) = 1 := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hmeas : Measurable (fun y : Euc m =>
      gaussianKernel m t (x - y) / referenceDensity m t x) := by
    unfold gaussianKernel
    fun_prop
  have hInt := (PhysicalChannel.integrable_gaussianKernel (Cloud.reference m) ht x).div_const
    (referenceDensity m t x)
  have hmap := integral_map
    (show AEMeasurable (Subtype.val : Word m → Euc m) (wordLaw m) from by fun_prop)
    (show AEStronglyMeasurable (fun y : Euc m =>
      gaussianKernel m t (x - y) / referenceDensity m t x)
      ((wordLaw m).map Subtype.val) from by rw [map_wordLaw]; exact hInt.aestronglyMeasurable)
  rw [map_wordLaw] at hmap
  rw [← hmap, integral_div]
  change referenceDensity m t x / referenceDensity m t x = 1
  exact div_self (referenceDensity_pos hm ht x).ne'

/-- The source's likelihood-weight revealing event for every fixed positive-time query. -/
theorem likelihoodWeight_visibility {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    bookLaw m {C | ∃ ij : WordIndex m, K < likelihoodWeight C t x ij} ≤
      ENNReal.ofReal (2 / K) := by
  have := isProbabilityMeasure_wordLaw hm
  let ell (y : Word m) : ℝ :=
    gaussianKernel m t (x - (y : Euc m)) / referenceDensity m t x
  have hmell : Measurable ell := by unfold ell gaussianKernel; fun_prop
  have h0ell (y : Word m) : 0 ≤ ell y :=
    div_nonneg (gaussianKernel_pos ht _).le (referenceDensity_pos hm ht x).le
  have hmean : ∫ y, ell y ∂wordLaw m = 1 := integral_likelihood_wordLaw_eq_one hm ht x
  have h := likelihood_union_bound (wordLaw m) m hmell h0ell hmean hK
  have he (C : Book m) (ij : WordIndex m) :
      ell (C ij) / (cloudSize m ij.1 : ℝ) = likelihoodWeight C t x ij := by
    dsimp [ell, likelihoodWeight]
    ring
  simpa only [he, bookLaw] using h

end DiffusionLower.Dense
