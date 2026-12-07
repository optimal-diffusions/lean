import SqrtDiffusion.Tests.GaussianDiagonalMGF
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Sharp tails of actual finite Gaussian diagonal quadratic forms -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace SqrtDiffusion.Tests

/-- Genuine exponential Markov, used below with proved actual Gaussian MGFs. -/
theorem exponential_markov_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Ω → ℝ) (hQ : Measurable Q) (θ threshold bound : ℝ) (hθ : 0 < θ)
    (hi : Integrable (fun ω => Real.exp (θ * Q ω)) μ)
    (hm : (∫ ω, Real.exp (θ * Q ω) ∂μ) ≤ Real.exp bound) :
    μ {ω | threshold < Q ω} ≤ ENNReal.ofReal (Real.exp (bound - θ * threshold)) := by
  let f := fun ω => ENNReal.ofReal (Real.exp (θ * Q ω))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hmarkov := meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable
    (show ENNReal.ofReal (Real.exp (θ * threshold)) ≠ 0 from
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
  have hinc : {ω | threshold < Q ω} ⊆ {ω | ENNReal.ofReal (Real.exp (θ * threshold)) ≤ f ω} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hθ.le)
  have hint : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal (Real.exp bound) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal hm
  apply (measure_mono hinc).trans (hmarkov.trans ?_)
  calc
    _ ≤ ENNReal.ofReal (Real.exp bound) / ENNReal.ofReal (Real.exp (θ * threshold)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]

variable {ι : Type*} [Fintype ι]

def diagonalFrobenius (weights : ι → ℝ) : ℝ := Real.sqrt (∑ i, weights i ^ 2)

theorem diagonalFrobenius_sq (weights : ι → ℝ) :
    diagonalFrobenius weights ^ 2 = ∑ i, weights i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem diagonalCenteredQuadratic_zero_of_frobenius_zero (weights : ι → ℝ)
    (hF : diagonalFrobenius weights = 0) : diagonalCenteredQuadratic weights = fun _ => 0 := by
  have hsum : ∑ i, weights i ^ 2 = 0 := by rw [← diagonalFrobenius_sq weights, hF]; norm_num
  have hw (i : ι) : weights i = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (weights j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp h
  funext g
  simp only [diagonalCenteredQuadratic, hw, zero_mul, Finset.sum_const_zero]

/-- Sharp lower tail with no excluded zero covariance or nonempty coordinate assumption. -/
theorem gaussian_diagonal_lower_tail (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)) {g | diagonalCenteredQuadratic weights g <
      -2 * diagonalFrobenius weights * Real.sqrt t} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases ht0 : t = 0
  · subst t
    simpa only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] using prob_le_one (μ := stdGaussian (EuclideanSpace ℝ ι))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hF0 : diagonalFrobenius weights = 0
  · rw [diagonalCenteredQuadratic_zero_of_frobenius_zero weights hF0, hF0]
    simp
  have hF : 0 < diagonalFrobenius weights := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hF0)
  let θ := Real.sqrt t / diagonalFrobenius weights
  have hθ : 0 < θ := div_pos (Real.sqrt_pos.mpr htpos) hF
  have hcoeff (i : ι) : -θ * weights i < 1 / 2 := by nlinarith [mul_nonneg hθ.le (hw i)]
  have hi := integrable_exp_diagonalCenteredQuadratic weights (-θ) hcoeff
  have hm := integral_exp_neg_diagonalCenteredQuadratic_upper weights θ hw hθ.le
  have h := exponential_markov_real (stdGaussian (EuclideanSpace ℝ ι))
    (fun g => -diagonalCenteredQuadratic weights g) (measurable_diagonalCenteredQuadratic weights |>.neg)
    θ (2 * diagonalFrobenius weights * Real.sqrt t) (θ ^ 2 * ∑ i, weights i ^ 2) hθ
    (by simpa only [neg_mul, mul_neg] using hi) (by simpa only [neg_mul, mul_neg] using hm)
  have hexp : θ ^ 2 * (∑ i, weights i ^ 2) - θ * (2 * diagonalFrobenius weights * Real.sqrt t) = -t := by
    rw [← diagonalFrobenius_sq weights]
    dsimp [θ]
    field_simp [hF.ne']
    nlinarith [Real.sq_sqrt ht]
  rw [hexp] at h
  have he : {g | diagonalCenteredQuadratic weights g < -2 * diagonalFrobenius weights * Real.sqrt t} =
      {g | 2 * diagonalFrobenius weights * Real.sqrt t < -diagonalCenteredQuadratic weights g} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hh <;> linarith
  rwa [← he] at h

/-- Sharp upper tail with the exact Gaussian Frobenius and operator-scale coefficients. -/
theorem gaussian_diagonal_upper_tail (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, weights i ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)) {g | 2 * diagonalFrobenius weights * Real.sqrt t + 2 * M * t <
      diagonalCenteredQuadratic weights g} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases ht0 : t = 0
  · subst t
    simpa only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] using prob_le_one (μ := stdGaussian (EuclideanSpace ℝ ι))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hF0 : diagonalFrobenius weights = 0
  · rw [diagonalCenteredQuadratic_zero_of_frobenius_zero weights hF0, hF0]
    have hMt : 0 ≤ 2 * M * t := by positivity
    simp [not_lt_of_ge hMt]
  have hF : 0 < diagonalFrobenius weights := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hF0)
  let θ := Real.sqrt t / (diagonalFrobenius weights + 2 * M * Real.sqrt t)
  have hden : 0 < diagonalFrobenius weights + 2 * M * Real.sqrt t := by positivity
  have hθ : 0 < θ := div_pos (Real.sqrt_pos.mpr htpos) hden
  have hsmall : 2 * θ * M < 1 := by
    dsimp [θ]
    rw [show 2 * (Real.sqrt t / (diagonalFrobenius weights + 2 * M * Real.sqrt t)) * M =
      (2 * Real.sqrt t * M) / (diagonalFrobenius weights + 2 * M * Real.sqrt t) by ring]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hcoeff (i : ι) : θ * weights i < 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left (hM i) hθ.le
    linarith
  have hi := integrable_exp_diagonalCenteredQuadratic weights θ hcoeff
  have hm := integral_exp_diagonalCenteredQuadratic_upper weights θ M hw hM hθ.le hsmall
  have h := exponential_markov_real (stdGaussian (EuclideanSpace ℝ ι))
    (diagonalCenteredQuadratic weights) (measurable_diagonalCenteredQuadratic weights)
    θ (2 * diagonalFrobenius weights * Real.sqrt t + 2 * M * t)
    (θ ^ 2 * (∑ i, weights i ^ 2) / (1 - 2 * θ * M)) hθ hi hm
  have hexp : θ ^ 2 * (∑ i, weights i ^ 2) / (1 - 2 * θ * M) -
      θ * (2 * diagonalFrobenius weights * Real.sqrt t + 2 * M * t) = -t := by
    rw [← diagonalFrobenius_sq weights]
    dsimp [θ]
    have htEq := Real.sq_sqrt ht
    field_simp [hden.ne', hF.ne']
    nlinarith
  rwa [hexp] at h

/-- Both deviations are controlled on the same actual Gaussian vector. -/
theorem gaussian_diagonal_two_sided_tail (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, weights i ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)) {g | diagonalCenteredQuadratic weights g <
      -2 * diagonalFrobenius weights * Real.sqrt t ∨
      2 * diagonalFrobenius weights * Real.sqrt t + 2 * M * t < diagonalCenteredQuadratic weights g}
      ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  change (stdGaussian (EuclideanSpace ℝ ι))
    ({g | diagonalCenteredQuadratic weights g < -2 * diagonalFrobenius weights * Real.sqrt t} ∪
      {g | 2 * diagonalFrobenius weights * Real.sqrt t + 2 * M * t < diagonalCenteredQuadratic weights g}) ≤ _
  calc
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) :=
      add_le_add (gaussian_diagonal_lower_tail weights hw t ht)
        (gaussian_diagonal_upper_tail weights hw M hM0 hM t ht)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

end SqrtDiffusion.Tests
