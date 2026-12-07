import SqrtDiffusion.Posterior.TiltConditioningLaw

/-! # Quantitative discarded moments for the actual conditioning event -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual moment supplies every polynomial-exponential moment with strict slack. -/
theorem integrable_tiltConditioning_statistic_rpow_exp (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c b q : ℝ)
    (hcb : b < c) (hq : 0 ≤ q)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ) :
    Integrable (fun ω => eulerTiltStatistic r (U ω) ^ q * Real.exp (b * eulerTiltStatistic r (U ω))) μ := by
  apply integrable_rpow_mul_exp_of_exponential (measurable_eulerTiltStatistic r hU)
    (fun ω => eulerTiltStatistic_nonneg r (U ω)) hq (show 0 < c - b by linarith)
  simpa only [add_sub_cancel] using hexp

/-- The exceptional event has a genuine weighted tail bound at every real moment order. -/
theorem integral_tiltConditioning_statistic_tail_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c b q K R : ℝ)
    (hcb : b < c) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    (∫ ω in (tiltConditioningSet r U R)ᶜ,
      eulerTiltStatistic r (U ω) ^ q * Real.exp (b * eulerTiltStatistic r (U ω)) ∂μ) ≤
      momentFactor q ((c - b) / 2) * Real.exp (K - ((c - b) / 2) * R ^ 2) := by
  let Θ := fun ω => eulerTiltStatistic r (U ω)
  have hΘ : ∀ ω, 0 ≤ Θ ω := fun ω => eulerTiltStatistic_nonneg r (U ω)
  have hm : Measurable Θ := measurable_eulerTiltStatistic r hU
  have ha : 0 < (c - b) / 2 := by linarith
  have he : b + 2 * ((c - b) / 2) = c := by ring
  have hi := integrable_tiltConditioning_statistic_rpow_exp r U hU c b q hcb hq hexp
  have hw := integrable_weightedExpTail hm hΘ hq ha (b := b) (R := R ^ 2) (by simpa only [he] using hexp)
  have hb := integral_weightedExpTail_le_of_moment_bound hm hΘ hq ha (b := b) (R := R ^ 2)
    (by simpa only [he] using hexp) (by simpa only [he] using hK)
  rw [← integral_indicator (measurableSet_tiltConditioningSet r U hU R).compl]
  apply (integral_mono (hi.indicator (measurableSet_tiltConditioningSet r U hU R).compl) hw _).trans hb
  intro ω
  by_cases hω : ω ∈ (tiltConditioningSet r U R)ᶜ
  · have ht : R ^ 2 ≤ eulerTiltStatistic r (U ω) := tiltConditioningSet_compl_subset r U R hR hω
    simp only [Set.indicator_of_mem hω, weightedExpTail, Θ, ite_eq_left ht]
    exact le_rfl
  · rw [Set.indicator_of_notMem hω]
    exact weightedExpTail_nonneg hΘ q b (R ^ 2) ω

variable [IsProbabilityMeasure μ]

/-- Actual exponential moments imply Bochner integrability of the signal. -/
theorem integrable_tiltConditioning_signal (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c : ℝ) (hc : 0 < c)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ) :
    Integrable U μ := by
  have hi := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 1 hc (by norm_num) hexp
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at hi
  refine ((integrable_const 1).add hi).mono' hU.aestronglyMeasurable ?_
  filter_upwards [] with ω
  have hn : ‖U ω‖ ^ 2 ≤ eulerTiltStatistic r (U ω) := by
    unfold eulerTiltStatistic; exact le_add_of_nonneg_right (abs_nonneg _)
  have hΘ := eulerTiltStatistic_nonneg r (U ω)
  change ‖U ω‖ ≤ 1 + eulerTiltStatistic r (U ω)
  nlinarith [sq_nonneg (‖U ω‖ - 1 / 2)]

theorem integral_tiltConditioning_norm_tail_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    (∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ∂μ) ≤
      (1 / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hi := (integrable_tiltConditioning_signal r U hU c hc hexp).norm
  have hiΘ := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 (1 / 2) hc (by norm_num) hexp
  simp only [zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hb := integral_tiltConditioning_statistic_tail_le r U hU c 0 (1 / 2) K R hc (by norm_num) hR hexp hK
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at hb
  have hm : momentFactor (1 / 2) (c / 2) = 1 / Real.sqrt c := by
    unfold momentFactor
    rw [show (1 / 2 : ℝ) / (c / 2) = c⁻¹ by field_simp, Real.inv_rpow hc.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hm] at hb
  have he : c / 2 * R ^ 2 = c * R ^ 2 / 2 := by ring
  apply (integral_mono hi.integrableOn hiΘ.integrableOn _).trans (by simpa only [he] using hb)
  intro ω
  dsimp only
  rw [← Real.sqrt_eq_rpow]
  have hn : ‖U ω‖ ^ 2 ≤ eulerTiltStatistic r (U ω) := by
    unfold eulerTiltStatistic; exact le_add_of_nonneg_right (abs_nonneg _)
  exact (Real.le_sqrt (norm_nonneg _) (eulerTiltStatistic_nonneg r (U ω))).mpr hn

theorem integral_tiltConditioning_projection_tail_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    (∫ ω in (tiltConditioningSet r U R)ᶜ, |⟪r, U ω⟫| ∂μ) ≤
      (2 / c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hip : Integrable (fun ω => ⟪r, U ω⟫) μ := (integrable_tiltConditioning_signal r U hU c hc hexp).const_inner r
  have hi : Integrable (fun ω => |⟪r, U ω⟫|) μ := by simpa only [Real.norm_eq_abs] using hip.norm
  have hiΘ := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 1 hc (by norm_num) hexp
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hb := integral_tiltConditioning_statistic_tail_le r U hU c 0 1 K R hc (by norm_num) hR hexp hK
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one, sub_zero] at hb
  have hm : momentFactor 1 (c / 2) = 2 / c := by unfold momentFactor; rw [Real.rpow_one]; field_simp
  rw [hm] at hb
  have he : c / 2 * R ^ 2 = c * R ^ 2 / 2 := by ring
  apply (integral_mono hi.integrableOn hiΘ.integrableOn _).trans (by simpa only [he] using hb)
  intro ω
  unfold eulerTiltStatistic
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem integrable_tiltConditioning_norm_sq (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c : ℝ) (hc : 0 < c)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ) :
    Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
  have hi := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 1 hc (by norm_num) hexp
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at hi
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold eulerTiltStatistic
  exact le_add_of_nonneg_right (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem integral_tiltConditioning_norm_sq_tail_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    (∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ) ≤
      (2 / c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hi := integrable_tiltConditioning_norm_sq r U hU c hc hexp
  have hiΘ := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 1 hc (by norm_num) hexp
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hb := integral_tiltConditioning_statistic_tail_le r U hU c 0 1 K R hc (by norm_num) hR hexp hK
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one, sub_zero] at hb
  have hm : momentFactor 1 (c / 2) = 2 / c := by unfold momentFactor; rw [Real.rpow_one]; field_simp
  rw [hm] at hb
  have he : c / 2 * R ^ 2 = c * R ^ 2 / 2 := by ring
  apply (integral_mono hi.integrableOn hiΘ.integrableOn _).trans (by simpa only [he] using hb)
  intro ω
  unfold eulerTiltStatistic
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- The actual conditional mean is exponentially small on the chosen cutoff. -/
theorem norm_tiltConditioningMean_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) (hcenter : ∫ ω, U ω ∂μ = 0) :
    ‖tiltConditioningMean μ r U R‖ ≤ (2 / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hm := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
  have hinv : (μ.real (tiltConditioningSet r U R))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < μ.real (tiltConditioningSet r U R))).2 (by linarith)
  have h := norm_tiltConditioningMean_le_tail r U hU
    (integrable_tiltConditioning_signal r U hU c hc hexp) R hcenter
  apply h.trans
  have hb := mul_le_mul hinv (integral_tiltConditioning_norm_tail_le r U hU c K R hc hR hexp hK)
    (integral_nonneg fun _ => norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  exact hb.trans_eq (by ring)

theorem abs_inner_tiltConditioningMean_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) (hcenter : ∫ ω, U ω ∂μ = 0) :
    |⟪r, tiltConditioningMean μ r U R⟫| ≤ (4 / c) * Real.exp (K - c * R ^ 2 / 2) := by
  have hm := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
  have hinv : (μ.real (tiltConditioningSet r U R))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < μ.real (tiltConditioningSet r U R))).2 (by linarith)
  have h := abs_inner_tiltConditioningMean_le_tail r U hU
    (integrable_tiltConditioning_signal r U hU c hc hexp) R hcenter
  apply h.trans
  have hb := mul_le_mul hinv (integral_tiltConditioning_projection_tail_le r U hU c K R hc hR hexp hK)
    (integral_nonneg fun _ => abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  exact hb.trans_eq (by ring)

end SqrtDiffusion.Posterior
