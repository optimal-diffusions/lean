import SqrtDiffusion.Posterior.TiltConditioningRecentering

/-! # Covariance and trace transport under actual probability restriction -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Raw restricted second moments retain their exact conditioning normalization. -/
theorem secondMoment_tiltConditioningLaw_eq (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) :
    secondMomentMatrix (μ := tiltConditioningLaw μ r U R) U = fun i j =>
      (μ.real (tiltConditioningSet r U R))⁻¹ *
        ∫ ω in tiltConditioningSet r U R, U ω i * U ω j ∂μ := by
  ext i j
  exact integral_tiltConditioningLaw _ r U R

omit [IsProbabilityMeasure μ] in
/-- The exact raw-moment difference isolates the discarded positive matrix. -/
theorem secondMoment_tiltConditioningLaw_sub_eq (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    (fun i j => secondMomentMatrix (μ := tiltConditioningLaw μ r U R) U i j - secondMomentMatrix (μ := μ) U i j) =
      fun i j => ((μ.real (tiltConditioningSet r U R))⁻¹ - 1) * secondMomentMatrix (μ := μ) U i j -
        (μ.real (tiltConditioningSet r U R))⁻¹ *
          realWeightedSecondMoment μ ((tiltConditioningSet r U R)ᶜ.indicator (fun _ => 1)) U i j := by
  have hs (i j : ι) : Integrable (fun ω => U ω i * U ω j) μ := by
    have h := integrable_coordinate_product_of_weighted_norm_sq (fun _ => 1) U measurable_const hU
      (by simpa using hi2) i j
    simpa using h
  rw [secondMoment_tiltConditioningLaw_eq]
  ext i j
  have he := integral_add_compl (measurableSet_tiltConditioningSet r U hU R) (hs i j)
  have ht : realWeightedSecondMoment μ ((tiltConditioningSet r U R)ᶜ.indicator (fun _ => 1)) U i j =
      ∫ ω in (tiltConditioningSet r U R)ᶜ, U ω i * U ω j ∂μ := by
    unfold realWeightedSecondMoment
    rw [← integral_indicator (measurableSet_tiltConditioningSet r U hU R).compl]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : ω ∈ (tiltConditioningSet r U R)ᶜ <;> simp [hω]
  rw [ht]
  change _ = ((μ.real (tiltConditioningSet r U R))⁻¹ - 1) * (∫ ω, U ω i * U ω j ∂μ) - _
  simp only [secondMomentMatrix]
  rw [← he]
  ring

omit [IsProbabilityMeasure μ] in
/-- The discarded positive matrix is bounded by its actual radial tail, without dimension loss. -/
theorem sqrt_frobeniusSq_tiltConditioningTailMoment_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      ((tiltConditioningSet r U R)ᶜ.indicator (fun _ => 1)) U)) ≤
        ∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ := by
  let A := (tiltConditioningSet r U R)ᶜ
  have hA : MeasurableSet A := (measurableSet_tiltConditioningSet r U hU R).compl
  have heq (ω : Ω) : |A.indicator (fun _ => (1 : ℝ)) ω| * ‖U ω‖ ^ 2 =
      A.indicator (fun ω => ‖U ω‖ ^ 2) ω := by by_cases hω : ω ∈ A <;> simp [hω]
  have hi : Integrable (fun ω => |A.indicator (fun _ => (1 : ℝ)) ω| * ‖U ω‖ ^ 2) μ := by
    simp_rw [heq]
    exact hi2.indicator hA
  have h := sqrt_frobeniusSq_realWeightedSecondMoment_le_integral (A.indicator (fun _ => 1)) U
    (measurable_const.indicator hA) hU hi
  simp_rw [heq] at h
  rwa [integral_indicator hA] at h

private theorem conditioning_inverse_bounds (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hmass : 1 / 2 ≤ μ.real (tiltConditioningSet r U R)) :
    (μ.real (tiltConditioningSet r U R))⁻¹ ≤ 2 ∧
      |(μ.real (tiltConditioningSet r U R))⁻¹ - 1| ≤ 2 * μ.real (tiltConditioningSet r U R)ᶜ := by
  let α := μ.real (tiltConditioningSet r U R)
  let δ := μ.real (tiltConditioningSet r U R)ᶜ
  have hαpos : 0 < α := by dsimp [α]; linarith
  have hsum : α + δ = 1 := by
    simpa only [α, δ, probReal_univ] using measureReal_add_measureReal_compl (μ := μ)
      (measurableSet_tiltConditioningSet r U hU R)
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hα : α ≤ 1 := by linarith
  have hi : α⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hαpos).2 (by dsimp [α]; linarith)
  have hi1 : 1 ≤ α⁻¹ := (one_le_inv₀ hαpos).2 hα
  have he : α⁻¹ - 1 = α⁻¹ * δ := by
    rw [show δ = 1 - α by linarith, mul_sub, inv_mul_cancel₀ hαpos.ne', mul_one]
  exact ⟨hi, by rw [abs_of_nonneg (by linarith : 0 ≤ α⁻¹ - 1), he]; exact mul_le_mul_of_nonneg_right hi hδ⟩

/-- Raw covariance comparison retains the original Frobenius scale and a dimension-free tail. -/
theorem sqrt_frobeniusSq_tiltConditioningCovariance_sub_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hmass : 1 / 2 ≤ μ.real (tiltConditioningSet r U R))
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (fun i j => realCenteredSecondMoment (tiltConditioningLaw μ r U R) U i j -
      secondMomentMatrix (μ := μ) U i j)) ≤
        2 * μ.real (tiltConditioningSet r U R)ᶜ * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        2 * (∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ) + ‖tiltConditioningMean μ r U R‖ ^ 2 := by
  have hA : μ (tiltConditioningSet r U R) ≠ 0 := by
    intro hz; simp only [measureReal_def, hz, ENNReal.toReal_zero] at hmass; norm_num at hmass
  let α := μ.real (tiltConditioningSet r U R)
  let S := secondMomentMatrix (μ := μ) U
  let T := realWeightedSecondMoment μ ((tiltConditioningSet r U R)ᶜ.indicator (fun _ => 1)) U
  let m := tiltConditioningMean μ r U R
  have heq : (fun i j => realCenteredSecondMoment (tiltConditioningLaw μ r U R) U i j - S i j) =
      fun i j => ((α⁻¹ - 1) * S i j + (-α⁻¹) * T i j) + (-1) * (m i * m j) := by
    rw [covariance_tiltConditioningLaw_eq_sub_mean r U hU R hA]
    have h := secondMoment_tiltConditioningLaw_sub_eq r U hU R hi2
    ext i j
    have he := congrFun (congrFun h i) j
    dsimp [α, S, T, m] at *
    linarith
  rw [heq]
  have ht := sqrt_frobeniusSq_add_le (fun i j => (α⁻¹ - 1) * S i j + (-α⁻¹) * T i j)
    (fun i j => (-1) * (m i * m j))
  have hs := sqrt_frobeniusSq_add_le (fun i j => (α⁻¹ - 1) * S i j) (fun i j => (-α⁻¹) * T i j)
  simp only [sqrt_frobeniusSq_const_mul, abs_neg, abs_one, one_mul] at ht hs
  have hm : Real.sqrt (frobeniusSq (fun i j => m i * m j)) = ‖m‖ ^ 2 := by
    rw [frobeniusSq_real_rank_one, show ‖m‖ ^ 4 = (‖m‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [hm] at ht
  have hinv := conditioning_inverse_bounds r U hU R hmass
  have hα0 : 0 ≤ α⁻¹ := by dsimp [α]; positivity
  rw [abs_of_nonneg hα0] at hs
  have htail := sqrt_frobeniusSq_tiltConditioningTailMoment_le r U hU R hi2
  calc
    _ ≤ |α⁻¹ - 1| * Real.sqrt (frobeniusSq S) + α⁻¹ * Real.sqrt (frobeniusSq T) + ‖m‖ ^ 2 :=
      ht.trans (add_le_add hs le_rfl)
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hinv.2 (Real.sqrt_nonneg _)
      · exact mul_le_mul hinv.1 htail (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)

omit [IsProbabilityMeasure μ] in
/-- The diagonal sum is exactly the radial second moment, with no dimension factor. -/
theorem sum_secondMomentMatrix_diagonal_of_integrable (U : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    (∑ i, secondMomentMatrix (μ := μ) U i i) = ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
  have hi (i : ι) : Integrable (fun ω => U ω i * U ω i) μ := by
    have h := integrable_coordinate_product_of_weighted_norm_sq (fun _ => 1) U measurable_const hU
      (by simpa using hi2) i i
    simpa using h
  simp only [secondMomentMatrix]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

/-- Trace error is transported through the actual radial tail, independently of Frobenius error. -/
theorem abs_trace_tiltConditioningCovariance_sub_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hmass : 1 / 2 ≤ μ.real (tiltConditioningSet r U R))
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    |(∑ i, realCenteredSecondMoment (tiltConditioningLaw μ r U R) U i i) -
      ∑ i, secondMomentMatrix (μ := μ) U i i| ≤
        2 * μ.real (tiltConditioningSet r U R)ᶜ * (∫ ω, ‖U ω‖ ^ 2 ∂μ) +
        2 * (∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ) + ‖tiltConditioningMean μ r U R‖ ^ 2 := by
  have hA : μ (tiltConditioningSet r U R) ≠ 0 := by
    intro hz; simp only [measureReal_def, hz, ENNReal.toReal_zero] at hmass; norm_num at hmass
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hi2A := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable_norm_pow'
  rw [covariance_tiltConditioningLaw_eq_sub_mean r U hU R hA, Finset.sum_sub_distrib,
    sum_secondMomentMatrix_diagonal_of_integrable U hU hi2A,
    sum_secondMomentMatrix_diagonal_of_integrable U hU hi2]
  have hm : (∑ i, tiltConditioningMean μ r U R i * tiltConditioningMean μ r U R i) =
      ‖tiltConditioningMean μ r U R‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp only [pow_two]
  rw [hm, integral_tiltConditioningLaw]
  let α := μ.real (tiltConditioningSet r U R)
  let I := ∫ ω, ‖U ω‖ ^ 2 ∂μ
  let T := ∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ
  let M := ‖tiltConditioningMean μ r U R‖ ^ 2
  have he := integral_add_compl (measurableSet_tiltConditioningSet r U hU R) hi2
  have hEq : α⁻¹ * (∫ ω in tiltConditioningSet r U R, ‖U ω‖ ^ 2 ∂μ) - M - I =
      ((α⁻¹ - 1) * I - α⁻¹ * T) - M := by
    dsimp [I, T]
    rw [← he]
    ring
  change |α⁻¹ * (∫ ω in tiltConditioningSet r U R, ‖U ω‖ ^ 2 ∂μ) - M - I| ≤ _
  rw [hEq]
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ M := sq_nonneg _
  have hα : 0 ≤ α⁻¹ := by dsimp [α]; positivity
  have hinv := conditioning_inverse_bounds r U hU R hmass
  calc
    _ ≤ |(α⁻¹ - 1) * I - α⁻¹ * T| + |M| := abs_sub _ _
    _ ≤ |(α⁻¹ - 1) * I| + |α⁻¹ * T| + |M| := add_le_add (abs_sub _ _) le_rfl
    _ = |α⁻¹ - 1| * I + α⁻¹ * T + M := by
      rw [abs_mul, abs_of_nonneg hI, abs_of_nonneg (mul_nonneg hα hT), abs_of_nonneg hM]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      exact add_le_add (mul_le_mul_of_nonneg_right hinv.2 hI) (mul_le_mul_of_nonneg_right hinv.1 hT)

/-- Splitting the exponential moment at its logarithmic scale yields the actual second-moment scale. -/
theorem integral_tiltConditioning_norm_sq_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K : ℝ) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ 4 * K / c := by
  have h := integral_rpow_mul_exp_le_split (measurable_const.mul (measurable_eulerTiltStatistic r hU))
    (fun ω => mul_nonneg hc.le (eulerTiltStatistic_nonneg r (U ω)))
    (p := 1) (a := 1 / 2) (b := 0) (R := 2 * K) (K := K)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by simpa using hexp) (by simpa using hK)
  have hiΘ := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 1 hc (by norm_num) hexp
  simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at hiΘ
  have hΘBound : (∫ ω, eulerTiltStatistic r (U ω) ∂μ) ≤ 4 * K / c := by
    simp only [Real.rpow_one, zero_mul, Real.exp_zero, mul_one] at h
    rw [show K - (1 / 2) * (2 * K) = 0 by ring, Real.exp_zero, mul_one] at h
    simp only [Pi.mul_apply] at h
    rw [integral_const_mul] at h
    norm_num [momentFactor] at h
    exact (le_div_iff₀ hc).2 (by linarith)
  exact (integral_mono (integrable_tiltConditioning_norm_sq r U hU c hc hexp) hiΘ
    (fun ω => le_add_of_nonneg_right (abs_nonneg ⟪r, U ω⟫))).trans hΘBound

/-- Both covariance and trace errors have the same dimension-free exponential scale. -/
theorem tiltConditioning_covariance_trace_error_le (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (c K R : ℝ)
    (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2 / 2) (hcenter : ∫ ω, U ω ∂μ = 0) :
    Real.sqrt (frobeniusSq (fun i j => realCenteredSecondMoment (tiltConditioningLaw μ r U R) U i j -
      secondMomentMatrix (μ := μ) U i j)) ≤ (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ∧
    |(∑ i, realCenteredSecondMoment (tiltConditioningLaw μ r U R) U i i) -
      ∑ i, secondMomentMatrix (μ := μ) U i i| ≤ (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) := by
  let E := Real.exp (K - c * R ^ 2 / 2)
  let δ := μ.real (tiltConditioningSet r U R)ᶜ
  let I := ∫ ω, ‖U ω‖ ^ 2 ∂μ
  let T := ∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ^ 2 ∂μ
  let m := tiltConditioningMean μ r U R
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hEhalf : E ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have hmass := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut'
  have hi2 := integrable_tiltConditioning_norm_sq r U hU c hc hexp
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hIbound := integral_tiltConditioning_norm_sq_le r U hU c K hc hK1 hexp hK
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hδ : δ ≤ E := (real_measure_tiltConditioningSet_compl_le r U hU c K R hc hR hexp hK).trans
    (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg R)]))
  have hT := integral_tiltConditioning_norm_sq_tail_le r U hU c K R hc hR hexp hK
  have hm := norm_tiltConditioningMean_le r U hU c K R hc hR hexp hK hcut' hcenter
  have hm2 : ‖m‖ ^ 2 ≤ (2 / c) * E := by
    have hs := pow_le_pow_left₀ (norm_nonneg m) hm 2
    have heq : ((2 / Real.sqrt c) * E) ^ 2 = (4 / c) * E ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc.le]; ring
    rw [heq] at hs
    apply hs.trans
    have he : E ^ 2 ≤ E / 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 4 / c by positivity)
    exact h.trans_eq (by ring)
  have hcommon : 2 * δ * I + 2 * T + ‖m‖ ^ 2 ≤ (14 * K / c) * E := by
    have hDI : δ * I ≤ E * (4 * K / c) := mul_le_mul hδ hIbound hI (by positivity)
    calc
      _ ≤ 2 * (E * (4 * K / c)) + 2 * ((2 / c) * E) + (2 / c) * E := by linarith
      _ = ((8 * K + 6) / c) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith : 8 * K + 6 ≤ 14 * K) hc.le) hE
  have hF : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ I := by
    have h := sqrt_frobeniusSq_realWeightedSecondMoment_le_integral (μ := μ) (fun _ => 1) U
      measurable_const hU (by simpa using hi2)
    have heq : realWeightedSecondMoment μ (fun _ => 1) U = secondMomentMatrix (μ := μ) U := by
      ext i j
      simp only [realWeightedSecondMoment, one_mul, secondMomentMatrix]
    rw [heq] at h
    simpa only [abs_one, one_mul] using h
  constructor
  · have h := sqrt_frobeniusSq_tiltConditioningCovariance_sub_le r U hU R hmass hi2
    apply h.trans
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2 * δ)) le_rfl) le_rfl).trans hcommon
  · exact (abs_trace_tiltConditioningCovariance_sub_le r U hU R hmass hi2).trans hcommon

end SqrtDiffusion.Posterior
