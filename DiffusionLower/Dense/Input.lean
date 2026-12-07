import DiffusionLower.Dense.Parameters
import DiffusionLower.Dense.Embedding
import DiffusionLower.Model.Class

/-!
# Actual admissible dense inputs

Source: `lem:common-embedding`. The support and moment promises are proved for
actual compactly supported probability laws, including the continuous reference
component. No statistical condition is imposed on a book.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Dense
noncomputable section

/-- A probability law supported in a closed ball has an actual singleton
external cover. The radius is the closed-cover radius, including its boundary. -/
theorem externalCoveringNumber_support_eq_one {d : ℕ} (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ᵐ x ∂ν, ‖x‖ ≤ R) :
    Metric.externalCoveringNumber (Real.toNNReal R) ν.support = (1 : ℕ) := by
  have hsupport : ν.support ⊆ Metric.closedBall 0 R :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall (by
      change ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbound)
  have hcover : Metric.IsCover (Real.toNNReal R) ν.support ({0} : Set (Euc d)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      Real.coe_toNNReal R hR] using hsupport
  apply le_antisymm
  · simpa only [Set.encard_singleton, Nat.cast_one] using hcover.externalCoveringNumber_le_encard
  · exact Order.one_le_iff_pos.mpr
      (Metric.externalCoveringNumber_pos_iff.mpr (Measure.nonempty_support
        (IsProbabilityMeasure.ne_zero ν)))

/-- Actual norm containment proves both model promises directly. In particular,
the second moment is bounded as a nonnegative integral before any real coercion. -/
theorem isAdmissiblePrior_of_ae_norm_le {d : ℕ} {D δ R : ℝ}
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hδ : 0 < δ) (hD : 1 ≤ D) (hR : 0 < R)
    (hbound : ∀ᵐ x ∂ν, ‖x‖ ≤ R)
    (hmoment : R^2 ≤ (d : ℝ)) (hcost : R^2/δ ≤ D) :
    IsAdmissiblePrior d D δ ν where
  isProbability := inferInstance
  second_moment := by
    calc
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν) ≤ ∫⁻ _, ENNReal.ofReal (R^2) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with x hx
        exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg x) hR.le).mpr hx)
      _ = ENNReal.ofReal (R^2) := by simp
      _ ≤ ENNReal.ofReal (d : ℝ) := ENNReal.ofReal_le_ofReal hmoment
      _ = (d : ℝ≥0∞) := by simp
  intrinsic := by
    have hc := SqrtDiffusion.Channel.intrinsicDimension_le_cover_cost (d := d) δ hδ
      (Real.toNNReal R) (Real.toNNReal_pos.mpr hR) ν.support
      (externalCoveringNumber_support_eq_one ν hR.le hbound) (le_refl 1)
    simp only [Nat.cast_one, Real.log_one, zero_add, Real.coe_toNNReal R hR.le] at hc
    exact hc.trans (max_le hD hcost)

/-- The actual scale taking physical terminal variance delta to the fixed local
terminal variance. -/
def inputScale (δ : ℝ) : ℝ := Real.sqrt (δ / terminalVariance)

theorem inputScale_pos {δ : ℝ} (hδ : 0 < δ) : 0 < inputScale δ :=
  Real.sqrt_pos.mpr (div_pos hδ terminalVariance_pos)

theorem inputScale_sq {δ : ℝ} (hδ : 0 < δ) :
    inputScale δ ^ 2 = δ / terminalVariance :=
  Real.sq_sqrt (div_nonneg hδ.le terminalVariance_pos.le)

/-- The source support radius after the actual dilation and padding. -/
def inputRadius (m : ℕ) (δ : ℝ) : ℝ := inputScale δ * (3 * Real.sqrt m)

theorem inputRadius_pos {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    0 < inputRadius m δ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold inputRadius
  exact mul_pos (inputScale_pos hδ) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hm0))

theorem inputRadius_sq {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    inputRadius m δ ^ 2 = 9 * (m : ℝ) * δ / terminalVariance := by
  rw [inputRadius, mul_pow, inputScale_sq hδ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

theorem inputRadius_cost_le {D δ : ℝ} (hD : dimensionThreshold ≤ D) (hδ : 0 < δ) :
    inputRadius (localDimension D) δ ^ 2 / δ ≤ D := by
  rw [inputRadius_sq hδ]
  have hfloor := localDimension_le_scaled (dimension_pos_of_threshold hD).le
  unfold dimensionScale at hfloor
  apply (div_le_iff₀ hδ).mpr
  apply (div_le_iff₀ terminalVariance_pos).mpr
  have ht := terminalVariance_pos
  nlinarith

theorem inputRadius_moment_le {d : ℕ} {D δ : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    inputRadius (localDimension D) δ ^ 2 ≤ (d : ℝ) := by
  have hc := (div_le_iff₀ hδ).mp (inputRadius_cost_le hD hδ)
  have hD0 := (dimension_pos_of_threshold hD).le
  exact hc.trans ((mul_le_of_le_one_right hD0 hδ1).trans hDd)

/-- Norm support is transported through an actual scalar multiple of an
isometric embedding. This helper applies to the full probability law. -/
theorem ae_norm_map_dilation_le {m d : ℕ} (J : Euc m →ₗᵢ[ℝ] Euc d)
    (ν : Measure (Euc m)) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ᵐ y ∂ν, ‖y‖ ≤ 3 * Real.sqrt m) :
    ∀ᵐ x ∂ν.map (fun y => inputScale δ • J y), ‖x‖ ≤ inputRadius m δ := by
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [hbound] with y hy
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inputScale_pos hδ), J.norm_map]
  exact mul_le_mul_of_nonneg_left hy (inputScale_pos hδ).le

/-- The literal dilated compact local probability law satisfies all prior
promises at the actual source floor. -/
theorem isAdmissiblePrior_map_dilation {d : ℕ} {D δ : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (J : Euc (localDimension D) →ₗᵢ[ℝ] Euc d)
    (ν : Measure (Euc (localDimension D))) [IsProbabilityMeasure ν]
    (hbound : ∀ᵐ y ∂ν, ‖y‖ ≤ 3 * Real.sqrt (localDimension D)) :
    IsAdmissiblePrior d D δ (ν.map (fun y => inputScale δ • J y)) := by
  have : IsProbabilityMeasure (ν.map (fun y => inputScale δ • J y)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact isAdmissiblePrior_of_ae_norm_le _ hδ
    (by linarith [dimensionThreshold_ge_two])
    (inputRadius_pos (localDimension_pos_of_threshold hD) hδ)
    (ae_norm_map_dilation_le J ν hδ hbound)
    (inputRadius_moment_le hD hDd hδ hδ1) (inputRadius_cost_le hD hδ)

/-- The fixed source budget fits the actual absolute ambient score coefficient.
This is scalar algebra on the proved floor estimate, independent of the book. -/
theorem twice_budget_le_score {D beta K : ℝ} (hD : dimensionThreshold ≤ D)
    (hK : 0 ≤ K) :
    2 * budget (localDimension D) visibilityBudgetConstant beta K ≤
      scoreConstant * beta^2 * K / D := by
  have h := mul_le_mul_of_nonneg_right (score_ratio_le hD)
    (mul_nonneg (sq_nonneg beta) hK)
  dsimp only [budget]
  convert h using 1 <;> ring

/-- The real source score energy gives the exact nonnegative model expression.
Genuine squared-error integrability is required before this generic conversion. -/
theorem normalized_lintegral_error_eq {m : ℕ} (ν : Measure (Euc m))
    (s : Field m) {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun x => ‖s t x - exactScore ν t x‖^2) (smoothed ν t)) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x - exactScore ν t x‖^2) ∂smoothed ν t) =
        ENNReal.ofReal (t * ∫ x, ‖s t x - exactScore ν t x‖^2 ∂smoothed ν t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun x => sq_nonneg _)), ENNReal.ofReal_mul ht]

/-- The actual exact local reference score, extended by zero to all queries. -/
def referenceField (m : ℕ) : Field m := fun t x =>
  if 0 < t then exactScore (Cloud.reference m) t x else 0

theorem measurable_referenceField {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceField m q.1 q.2) := by
  have : IsProbabilityMeasure (Cloud.reference m) := Cloud.isProbabilityMeasure_reference hm
  have hmeas : Measurable (fun q : Query m =>
      if 0 < q.1 then q.1⁻¹ • (referenceMean m q.1 q.2 - q.2) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_fst.inv.smul ((measurable_referenceMean hm).sub measurable_snd)) measurable_const
  convert hmeas using 1
  funext q
  by_cases ht : 0 < q.1
  · simp only [referenceField, ht, ite_true, referenceMean,
      PhysicalChannel.exactScore_eq _ (memLp_id_reference hm) ht]
  · simp only [referenceField, ht, ite_false]

/-- Every permitted ambient variance maps above the fixed local terminal
variance under the actual scale. -/
theorem terminalVariance_le_scaledVariance {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    terminalVariance ≤ t / inputScale δ^2 := by
  rw [inputScale_sq hδ]
  apply (le_div_iff₀ (div_pos hδ terminalVariance_pos)).mpr
  simpa only [mul_div_cancel₀ _ terminalVariance_pos.ne'] using ht

/-- The actual local oracle energy estimate already has the exact model's
nonnegative-integral form, for every book. -/
theorem local_oracle_score_error_le {D beta K t : ℝ}
    (hD : dimensionThreshold ≤ D) (C : Book (localDimension D))
    (hbeta : 0 < beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (ht : terminalVariance ≤ t) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖oracle C beta K terminalVariance
        (budget (localDimension D) visibilityBudgetConstant beta K) t x -
          exactScore (prior C beta) t x‖^2) ∂smoothed (prior C beta) t) ≤
      ENNReal.ofReal (scoreConstant * beta^2 * K / D) := by
  have hm := localDimension_pos_of_threshold hD
  have ht0 := terminalVariance_pos
  have htpos := ht0.trans_le ht
  rw [normalized_lintegral_error_eq _ _ htpos.le
    (integrable_oracle_error hm C hbeta.le hbeta' hK htpos _ _)]
  exact ENNReal.ofReal_le_ofReal ((oracle_budget_energy_le hm C hbeta hbeta' hK ht0 ht
    visibilityBudgetConstant_pos).trans (twice_budget_le_score hD hK.le))

/-- The actual ambient dense prior, with canonical padding and the fixed scale. -/
def ambientDensePrior {m d : ℕ} (hmd : m ≤ d) (δ : ℝ) (C : Book m) (beta : ℝ) :
    Measure (Euc d) := embeddedPrior hmd (inputScale δ) (prior C beta)

/-- The actual ambient dense score field at the fixed source budget. -/
def ambientDenseField {m d : ℕ} (hmd : m ≤ d) (δ : ℝ) (C : Book m) (beta K : ℝ) : Field d :=
  embeddedField hmd (inputScale δ)
    (oracle C beta K terminalVariance (budget m visibilityBudgetConstant beta K))

/-- Joint Borel measurability of the actual ambient family. -/
theorem measurable_ambientDenseField {m d : ℕ} (hmd : m ≤ d) (hm : 1 ≤ m)
    (δ : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (K : ℝ) :
    Measurable (fun p : Book m × Query d =>
      ambientDenseField hmd δ p.1 beta K p.2.1 p.2.2) :=
  embeddedField_joint_measurable hmd (inputScale δ)
    (fun C : Book m => oracle C beta K terminalVariance (budget m visibilityBudgetConstant beta K))
    (measurable_oracle hm hbeta hbeta' K terminalVariance
      (budget m visibilityBudgetConstant beta K))

/-- The actual ambient dense field satisfies the all-variance score promise. -/
theorem isAdmissibleField_ambientDenseField {d : ℕ} {D δ esc beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ)
    (hbeta : 0 < beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (hscore : scoreConstant*beta^2*K/D ≤ esc^2)
    (C : Book (localDimension D)) :
    IsAdmissibleField d δ esc
      (ambientDensePrior (localDimension_le_ambient_of_threshold hD hDd) δ C beta)
      (ambientDenseField (localDimension_le_ambient_of_threshold hD hDd) δ C beta K) := by
  have hm := localDimension_pos_of_threshold hD
  have hmd := localDimension_le_ambient_of_threshold hD hDd
  have : IsProbabilityMeasure (prior C beta) := isProbabilityMeasure_prior hm C hbeta.le (by linarith)
  have hlocal : Measurable (oracle C beta K terminalVariance
      (budget (localDimension D) visibilityBudgetConstant beta K)).onQueries :=
    (measurable_oracle hm hbeta.le hbeta' K terminalVariance
      (budget (localDimension D) visibilityBudgetConstant beta K)).comp
      (show Measurable (fun q : Query (localDimension D) => (C, q)) from
        measurable_const.prodMk measurable_id)
  constructor
  · exact measurable_embeddedField hmd (inputScale δ)
      (oracle C beta K terminalVariance (budget (localDimension D) visibilityBudgetConstant beta K)) hlocal
  · intro t ht
    change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
      (‖embeddedField hmd (inputScale δ)
        (oracle C beta K terminalVariance (budget (localDimension D) visibilityBudgetConstant beta K)) t x -
        exactScore (embeddedPrior hmd (inputScale δ) (prior C beta)) t x‖^2)
      ∂smoothed (embeddedPrior hmd (inputScale δ) (prior C beta)) t) ≤ _
    rw [embeddedField_energy_identity hmd (inputScale_pos hδ) (hδ.trans_le ht)
      (prior C beta) (memLp_id_prior hm C hbeta.le (by linarith))
      (oracle C beta K terminalVariance (budget (localDimension D) visibilityBudgetConstant beta K)) hlocal]
    exact (local_oracle_score_error_le hD C hbeta hbeta' hK
      (terminalVariance_le_scaledVariance hδ ht)).trans (ENNReal.ofReal_le_ofReal hscore)

/-- An actual dense book gives an admissible input. Every analytic promise is
proved from its actual compact prior and the actual oracle's enforced budget. -/
def denseInput {d : ℕ} {D δ esc beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbeta : 0 < beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (hscore : scoreConstant*beta^2*K/D ≤ esc^2)
    (C : Book (localDimension D)) : Input d D δ esc where
  prior := ambientDensePrior (localDimension_le_ambient_of_threshold hD hDd) δ C beta
  field := ambientDenseField (localDimension_le_ambient_of_threshold hD hDd) δ C beta K
  prior_ok := by
    have : IsProbabilityMeasure (prior C beta) :=
      isProbabilityMeasure_prior (localDimension_pos_of_threshold hD) C hbeta.le (by linarith)
    exact isAdmissiblePrior_map_dilation hD hDd hδ hδ1
      (padding (localDimension_le_ambient_of_threshold hD hDd)) _ (ae_norm_prior_le C beta)
  field_ok := isAdmissibleField_ambientDenseField hD hDd hδ hbeta hbeta' hK hscore C

/-- The actual reference experiment, with the same geometric scale and the
exact positive-time score extended by zero. -/
def referenceInput {d : ℕ} {D δ esc : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Input d D δ esc where
  prior := embeddedPrior (localDimension_le_ambient_of_threshold hD hDd) (inputScale δ)
    (Cloud.reference (localDimension D))
  field := embeddedField (localDimension_le_ambient_of_threshold hD hDd) (inputScale δ)
    (referenceField (localDimension D))
  prior_ok := by
    have : IsProbabilityMeasure (Cloud.reference (localDimension D)) :=
      Cloud.isProbabilityMeasure_reference (localDimension_pos_of_threshold hD)
    exact isAdmissiblePrior_map_dilation hD hDd hδ hδ1
      (padding (localDimension_le_ambient_of_threshold hD hDd)) _ (ae_norm_reference_le _)
  field_ok := by
    have hm := localDimension_pos_of_threshold hD
    have hmd := localDimension_le_ambient_of_threshold hD hDd
    have : IsProbabilityMeasure (Cloud.reference (localDimension D)) :=
      Cloud.isProbabilityMeasure_reference hm
    refine ⟨measurable_embeddedField hmd _ _ (measurable_referenceField hm), fun t ht => ?_⟩
    rw [embeddedField_energy_identity hmd (inputScale_pos hδ) (hδ.trans_le ht)
      _ (memLp_id_reference hm) (referenceField (localDimension D)) (measurable_referenceField hm)]
    have hlocal := localVariance_pos (inputScale_pos hδ) (hδ.trans_le ht)
    simp only [referenceField, hlocal, ite_true, sub_self, norm_zero, zero_pow (by norm_num : 2≠0),
      ENNReal.ofReal_zero, lintegral_zero, mul_zero]
    exact zero_le

end
end DiffusionLower.Dense
