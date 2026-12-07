import SqrtDiffusion.Probability.MeanHellinger
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Dimension-free Hilbert-valued mean comparison

Scalar projection in the direction of the mean difference transfers the
constant-4, threshold-1/2 scalar theorem without coordinate summation.
Both laws explicitly have finite second moments. The covariance corollary
uses Mathlib's centered `covarianceBilin`, whose operator norm controls
directional variances. The separate `covarianceOperator` API is uncentered.
The complex wrapper uses the underlying real Hilbert structure.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem mean_norm_sub_sq_le_four_hellinger_of_directional_variance
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (C : ℝ) (hC : 0 ≤ C)
    (hvar : ∀ v : E, variance (fun x ↦ inner ℝ v (f x)) P +
      variance (fun x ↦ inner ℝ v (f x)) Q ≤ C * ‖v‖ ^ 2)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ^ 2 ≤ 4 * squaredHellinger P Q * C := by
  let d := (∫ x, f x ∂P) - ∫ x, f x ∂Q
  have hh : 0 ≤ 4 * squaredHellinger P Q := mul_nonneg (by norm_num)
    (squaredHellinger_nonneg P Q)
  by_cases hd : d = 0
  · change ‖d‖ ^ 2 ≤ _
    simpa [hd] using mul_nonneg hh hC
  have h := mean_sub_sq_le_four_hellinger_mul_variance_add P Q
    (fun x ↦ inner ℝ d (f x)) (hfP.const_inner d) (hfQ.const_inner d) hH
  have heq : (∫ x, inner ℝ d (f x) ∂P) - ∫ x, inner ℝ d (f x) ∂Q = ‖d‖ ^ 2 := by
    rw [integral_inner (hfP.integrable one_le_two), integral_inner (hfQ.integrable one_le_two),
      ← inner_sub_right]
    exact real_inner_self_eq_norm_sq d
  rw [heq, abs_of_nonneg (sq_nonneg _)] at h
  have hv := mul_le_mul_of_nonneg_left (hvar d) hh
  have hprod : ‖d‖ ^ 2 * ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 * (4 * squaredHellinger P Q * C) := by
    nlinarith only [h, hv]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hd))).mp (by simpa only [mul_comm] using hprod)

theorem variance_inner_le_norm_sq_mul_centered_second_moment
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) (hf : MemLp f 2 P) (v : E) :
    variance (fun x ↦ inner ℝ v (f x)) P ≤
      ‖v‖ ^ 2 * ∫ x, ‖f x - ∫ y, f y ∂P‖ ^ 2 ∂P := by
  let m := ∫ y, f y ∂P
  have hp : MemLp (fun x ↦ inner ℝ v (f x)) 2 P := hf.const_inner v
  have hc : MemLp (fun x ↦ f x - m) 2 P := hf.sub (memLp_const m)
  rw [variance_eq_integral hp.aemeasurable, integral_inner (hf.integrable one_le_two),
    ← integral_const_mul]
  apply integral_mono ((hp.sub (memLp_const (inner ℝ v m))).integrable_sq)
    (hc.norm.integrable_sq.const_mul _)
  intro x
  change (inner ℝ v (f x) - inner ℝ v m) ^ 2 ≤ ‖v‖ ^ 2 * ‖f x - m‖ ^ 2
  rw [← inner_sub_right]
  have h := norm_inner_le_norm (𝕜 := ℝ) v (f x - m)
  rw [Real.norm_eq_abs] at h
  have hs := (sq_le_sq₀ (abs_nonneg (inner ℝ v (f x - m)))
    (mul_nonneg (norm_nonneg v) (norm_nonneg (f x - m)))).2 h
  simpa only [sq_abs, mul_pow] using hs

theorem mean_norm_sub_sq_le_four_hellinger_mul_centered_second_moment_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ^ 2 ≤ 4 * squaredHellinger P Q *
      ((∫ x, ‖f x - ∫ y, f y ∂P‖ ^ 2 ∂P) +
       (∫ x, ‖f x - ∫ y, f y ∂Q‖ ^ 2 ∂Q)) := by
  apply mean_norm_sub_sq_le_four_hellinger_of_directional_variance P Q f hfP hfQ _
    (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) _ hH
  intro v
  have hp := variance_inner_le_norm_sq_mul_centered_second_moment P f hfP v
  have hq := variance_inner_le_norm_sq_mul_centered_second_moment Q f hfQ v
  nlinarith only [hp, hq]

/-- Centered covariance form, using its existing Mathlib operator norm. -/
theorem mean_norm_sub_sq_le_four_hellinger_mul_covarianceBilin_norm_add
    [MeasurableSpace E] [BorelSpace E]
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : MemLp id 2 P) (hQ : MemLp id 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    ‖(∫ x, x ∂P) - ∫ x, x ∂Q‖ ^ 2 ≤
      4 * squaredHellinger P Q * (‖covarianceBilin P‖ + ‖covarianceBilin Q‖) := by
  apply mean_norm_sub_sq_le_four_hellinger_of_directional_variance P Q id hP hQ (‖covarianceBilin P‖ + ‖covarianceBilin Q‖)
    (add_nonneg (norm_nonneg (covarianceBilin P)) (norm_nonneg (covarianceBilin Q))) _ hH
  intro v
  have hp := (le_abs_self (covarianceBilin P v v)).trans
    (by simpa only [Real.norm_eq_abs] using (covarianceBilin P).le_opNorm₂ v v)
  have hq := (le_abs_self (covarianceBilin Q v v)).trans
    (by simpa only [Real.norm_eq_abs] using (covarianceBilin Q).le_opNorm₂ v v)
  rw [covarianceBilin_self hP] at hp
  rw [covarianceBilin_self hQ] at hq
  dsimp only [id]
  nlinarith only [hp, hq]

/-- Complex Hilbert spaces use their realification; the norm and second moments are unchanged. -/
theorem complex_mean_norm_sub_sq_le_four_hellinger_mul_centered_second_moment_add
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → F) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ^ 2 ≤ 4 * squaredHellinger P Q *
      ((∫ x, ‖f x - ∫ y, f y ∂P‖ ^ 2 ∂P) +
       (∫ x, ‖f x - ∫ y, f y ∂Q‖ ^ 2 ∂Q)) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  exact mean_norm_sub_sq_le_four_hellinger_mul_centered_second_moment_add P Q f hfP hfQ hH
end SqrtDiffusion
