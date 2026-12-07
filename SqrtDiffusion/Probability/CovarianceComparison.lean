import SqrtDiffusion.Probability.HilbertMeanHellinger

/-!
# Covariance comparison on a fixed underlying law space

The source applies mean comparison to Y = exp(u) X₀ while both divergences
remain on the X₀ carrier. These interfaces therefore leave Hellinger on P,Q
and represent centered covariance of Y by Mathlib covarianceBilin(P.map Y).
The all-directions quadratic-form inequality is the coordinate-free meaning
of the rank-one covariance-order bound; no matrix representation is assumed.
-/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Covariance-order comparison, expressed on each scalar projection of the original observable. -/
theorem inner_mean_sub_sq_le_four_hellinger_mul_variance_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) (v : E) :
    (inner ℝ v ((∫ x, f x ∂P) - ∫ x, f x ∂Q)) ^ 2 ≤
      4 * squaredHellinger P Q *
        (variance (fun x ↦ inner ℝ v (f x)) P + variance (fun x ↦ inner ℝ v (f x)) Q) := by
  have h := mean_sub_sq_le_four_hellinger_mul_variance_add P Q
    (fun x ↦ inner ℝ v (f x)) (hfP.const_inner v) (hfQ.const_inner v) hH
  rw [integral_inner (hfP.integrable one_le_two), integral_inner (hfQ.integrable one_le_two),
    ← inner_sub_right, sq_abs] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E]

/-- The covariance form of an observable's law is its directional variance on the original carrier. -/
theorem covarianceBilin_map_self_eq_variance
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) (hf : Measurable f) (hfP : MemLp f 2 P) (v : E) :
    covarianceBilin (P.map f) v v = variance (fun x ↦ inner ℝ v (f x)) P := by
  have hid : MemLp id 2 (P.map f) :=
    (memLp_map_measure_iff hfP.aestronglyMeasurable.aestronglyMeasurable_id_map
      hf.aemeasurable).2 hfP
  rw [covarianceBilin_self hid, variance_map (by fun_prop) hf.aemeasurable]
  rfl

/-- Quadratic-form covariance order with Hellinger measured on the fixed base carrier. -/
theorem inner_mean_sub_sq_le_four_hellinger_mul_covarianceBilin_map_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hf : Measurable f) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) (v : E) :
    (inner ℝ v ((∫ x, f x ∂P) - ∫ x, f x ∂Q)) ^ 2 ≤
      4 * squaredHellinger P Q *
        (covarianceBilin (P.map f) v v + covarianceBilin (Q.map f) v v) := by
  rw [covarianceBilin_map_self_eq_variance P f hf hfP,
    covarianceBilin_map_self_eq_variance Q f hf hfQ]
  exact inner_mean_sub_sq_le_four_hellinger_mul_variance_add P Q f hfP hfQ hH v

/-- Dimension-free covariance norm control, keeping both divergences on the original law space. -/
theorem mean_norm_sub_sq_le_four_hellinger_mul_covarianceBilin_map_norm_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → E) (hf : Measurable f) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ^ 2 ≤ 4 * squaredHellinger P Q *
      (‖covarianceBilin (P.map f)‖ + ‖covarianceBilin (Q.map f)‖) := by
  apply mean_norm_sub_sq_le_four_hellinger_of_directional_variance P Q f hfP hfQ
    (‖covarianceBilin (P.map f)‖ + ‖covarianceBilin (Q.map f)‖)
    (add_nonneg (norm_nonneg (covarianceBilin (P.map f)))
      (norm_nonneg (covarianceBilin (Q.map f)))) _ hH
  intro v
  rw [← covarianceBilin_map_self_eq_variance P f hf hfP,
    ← covarianceBilin_map_self_eq_variance Q f hf hfQ]
  have hp := (le_abs_self (covarianceBilin (P.map f) v v)).trans
    (by simpa only [Real.norm_eq_abs] using (covarianceBilin (P.map f)).le_opNorm₂ v v)
  have hq := (le_abs_self (covarianceBilin (Q.map f) v v)).trans
    (by simpa only [Real.norm_eq_abs] using (covarianceBilin (Q.map f)).le_opNorm₂ v v)
  nlinarith only [hp, hq]
end SqrtDiffusion
