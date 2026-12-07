import SqrtDiffusion.Posterior.LocalTiltPerturbation

/-!
# The actual bilinear Euler-offset tilt exponent

Elementary parameter bounds discharge the generic quantitative perturbation
hypothesis. No concrete channel likelihood identification or source-facing local
posterior theorem is asserted here.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ComplexConjugate

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Complex bilinear extension of a real dot product: the complex coefficient is not conjugated. -/
def complexBilinearRealDot (Δ : EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) : ℂ :=
  ∑ i, Δ i * (U i : ℂ)

theorem complexBilinearRealDot_add (Δ Δ' : EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) :
    complexBilinearRealDot (Δ + Δ') U = complexBilinearRealDot Δ U + complexBilinearRealDot Δ' U := by
  simp [complexBilinearRealDot, add_mul, Finset.sum_add_distrib]

theorem complexBilinearRealDot_smul (a : ℂ) (Δ : EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) :
    complexBilinearRealDot (a • Δ) U = a * complexBilinearRealDot Δ U := by
  simp [complexBilinearRealDot, Finset.mul_sum, mul_assoc]

def conjugateEuclideanVector (Δ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => conj (Δ i))

theorem norm_conjugateEuclideanVector (Δ : EuclideanSpace ℂ ι) :
    ‖conjugateEuclideanVector Δ‖ = ‖Δ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [conjugateEuclideanVector]

/-- A Hermitian inner product representation is used only after conjugating the test vector. -/
theorem complexBilinearRealDot_eq_inner (Δ : EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) :
    complexBilinearRealDot Δ U = inner ℂ (conjugateEuclideanVector Δ) (realEuclideanComplexification U) := by
  simp [complexBilinearRealDot, EuclideanSpace.inner_eq_star_dotProduct,
    conjugateEuclideanVector, realEuclideanComplexification, dotProduct, mul_comm]

theorem norm_complexBilinearRealDot_le (Δ : EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) :
    ‖complexBilinearRealDot Δ U‖ ≤ ‖Δ‖ * ‖U‖ := by
  rw [complexBilinearRealDot_eq_inner]
  simpa only [norm_conjugateEuclideanVector, realEuclideanComplexification.norm_map] using
    norm_inner_le_norm (conjugateEuclideanVector Δ) (realEuclideanComplexification U)

/-- The spatial dependence is an actual continuous complex-linear map. -/
def complexBilinearRealDotCLM (U : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun Δ => complexBilinearRealDot Δ U
      map_add' := fun Δ Δ' => complexBilinearRealDot_add Δ Δ' U
      map_smul' := fun a Δ => complexBilinearRealDot_smul a Δ U }
    ‖U‖ (fun Δ => by
      change ‖complexBilinearRealDot Δ U‖ ≤ ‖U‖ * ‖Δ‖
      simpa only [mul_comm] using norm_complexBilinearRealDot_le Δ U)

theorem complexBilinearRealDot_complexification (r U : EuclideanSpace ℝ ι) :
    complexBilinearRealDot (realEuclideanComplexification r) U = (⟪r, U⟫ : ℂ) := by
  simp [complexBilinearRealDot, realEuclideanComplexification,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_comm]

/-- The statistic from the local posterior hypothesis. -/
def eulerTiltStatistic (r U : EuclideanSpace ℝ ι) : ℝ := ‖U‖ ^ 2 + |⟪r, U⟫|

theorem eulerTiltStatistic_nonneg (r U : EuclideanSpace ℝ ι) : 0 ≤ eulerTiltStatistic r U := by
  unfold eulerTiltStatistic
  positivity

theorem norm_le_sqrt_eulerTiltStatistic (r U : EuclideanSpace ℝ ι) :
    ‖U‖ ≤ Real.sqrt (eulerTiltStatistic r U) := by
  rw [← Real.sqrt_sq (norm_nonneg U)]
  apply Real.sqrt_le_sqrt
  unfold eulerTiltStatistic
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- The expanded Euler-offset exponent, with `v=exp τ` and bilinear spatial dependence. -/
def eulerTiltExponent (τ : ℂ) (Δ : EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι) : ℂ :=
  (Complex.exp τ - 1) * (⟪r, U⟫ : ℂ) + Complex.exp τ * complexBilinearRealDot Δ U -
    ((Complex.exp τ) ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ)

/-- Exact agreement with the source's single affine-vector bilinear exponent. -/
theorem eulerTiltExponent_eq_bilinear (τ : ℂ) (Δ : EuclideanSpace ℂ ι)
    (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponent τ Δ r U =
      complexBilinearRealDot ((Complex.exp τ - 1) • realEuclideanComplexification r +
        Complex.exp τ • Δ) U - ((Complex.exp τ) ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ) := by
  rw [complexBilinearRealDot_add, complexBilinearRealDot_smul, complexBilinearRealDot_smul,
    complexBilinearRealDot_complexification]
  rfl

theorem norm_cexp_le_three_of_norm_le_one {τ : ℂ} (hτ : ‖τ‖ ≤ 1) : ‖Complex.exp τ‖ ≤ 3 := by
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((le_abs_self τ.re).trans
    ((Complex.abs_re_le_norm τ).trans hτ))).trans Real.exp_one_lt_three.le

theorem norm_cexp_sq_sub_one_le_eight {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖(Complex.exp τ) ^ 2 - 1‖ ≤ 8 * ‖τ‖ := by
  have heq : (Complex.exp τ) ^ 2 - 1 = (Complex.exp τ - 1) * (Complex.exp τ + 1) := by ring
  have hadd : ‖Complex.exp τ + 1‖ ≤ 4 := by
    have h := norm_add_le (Complex.exp τ) (1 : ℂ)
    simp only [norm_one] at h
    linarith [norm_cexp_le_three_of_norm_le_one hτ]
  rw [heq, norm_mul]
  have h := mul_le_mul (Complex.norm_exp_sub_one_le hτ) hadd (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖τ‖)
  nlinarith

/-- Explicit dimension-free bound for the actual exponent; constants `9` and `3` are conservative. -/
theorem norm_eulerTiltExponent_le {τ : ℂ} (hτ : ‖τ‖ ≤ 1) (Δ : EuclideanSpace ℂ ι)
    (r U : EuclideanSpace ℝ ι) :
    ‖eulerTiltExponent τ Δ r U‖ ≤ 9 * ‖τ‖ * eulerTiltStatistic r U +
      3 * ‖Δ‖ * Real.sqrt (eulerTiltStatistic r U) := by
  have hlin : ‖(Complex.exp τ - 1) * (⟪r, U⟫ : ℂ)‖ ≤ 2 * ‖τ‖ * |⟪r, U⟫| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hτ) (abs_nonneg _)
  have hspace : ‖Complex.exp τ * complexBilinearRealDot Δ U‖ ≤
      3 * ‖Δ‖ * Real.sqrt (eulerTiltStatistic r U) := by
    rw [norm_mul]
    have hdot := (norm_complexBilinearRealDot_le Δ U).trans
      (mul_le_mul_of_nonneg_left (norm_le_sqrt_eulerTiltStatistic r U) (norm_nonneg _))
    have h := mul_le_mul (norm_cexp_le_three_of_norm_le_one hτ) hdot (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 3)
    simpa only [mul_assoc] using h
  have hquad : ‖((Complex.exp τ) ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ)‖ ≤ 4 * ‖τ‖ * ‖U‖ ^ 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    norm_num
    have h := mul_le_mul_of_nonneg_right (norm_cexp_sq_sub_one_le_eight hτ) (sq_nonneg ‖U‖)
    nlinarith
  have htri := (norm_sub_le
    ((Complex.exp τ - 1) * (⟪r, U⟫ : ℂ) + Complex.exp τ * complexBilinearRealDot Δ U)
    (((Complex.exp τ) ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  unfold eulerTiltExponent
  apply htri.trans
  unfold eulerTiltStatistic at *
  nlinarith [mul_nonneg (norm_nonneg τ) (sq_nonneg ‖U‖),
    mul_nonneg (norm_nonneg τ) (abs_nonneg ⟪r, U⟫)]

/-- One fixed radius constant controlling both time and spatial offsets. -/
def eulerTiltCommonRadius (c : ℝ) : ℝ := min 1 (min (c / 2304) (Real.sqrt c / 768))

theorem eulerTiltCommonRadius_pos {c : ℝ} (hc : 0 < c) : 0 < eulerTiltCommonRadius c := by
  unfold eulerTiltCommonRadius
  have hs := Real.sqrt_pos.mpr hc
  positivity

theorem eulerTiltCommonRadius_le_one (c : ℝ) : eulerTiltCommonRadius c ≤ 1 := min_le_left _ _

theorem eulerTiltCommonRadius_le_time (c : ℝ) : eulerTiltCommonRadius c ≤ c / 2304 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem eulerTiltCommonRadius_le_space (c : ℝ) : eulerTiltCommonRadius c ≤ Real.sqrt c / 768 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The proposed common radii give explicit transformed smallness with room to spare. -/
theorem eulerTilt_commonRadius_parameters {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K) :
    ‖τ‖ ≤ 1 ∧
      ((9 * ‖τ‖) / c) * K + ((3 * ‖Δ‖) / Real.sqrt c) * Real.sqrt K ≤ 1 / 128 := by
  have hKpos : 0 < K := by linarith
  have hrootK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hrootc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hτK := (le_div_iff₀ hKpos).mp hτ
  have hΔK := (le_div_iff₀ hrootK).mp hΔ
  have ht : ‖τ‖ ≤ 1 := by
    have hR := eulerTiltCommonRadius_le_one c
    nlinarith [norm_nonneg τ]
  have htime : ((9 * ‖τ‖) / c) * K ≤ 1 / 256 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hc).mpr
    have hR := eulerTiltCommonRadius_le_time c
    nlinarith
  have hspace : ((3 * ‖Δ‖) / Real.sqrt c) * Real.sqrt K ≤ 1 / 256 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hrootc).mpr
    have hR := eulerTiltCommonRadius_le_space c
    nlinarith
  exact ⟨ht, by linarith⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
  {U : Ω → EuclideanSpace ℝ ι}

theorem measurable_eulerTiltStatistic (r : EuclideanSpace ℝ ι) (hU : Measurable U) :
    Measurable (fun x => eulerTiltStatistic r (U x)) := by
  unfold eulerTiltStatistic
  have hinner : Measurable (fun x => ⟪r, U x⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hU
  have habs : Measurable (fun x => |⟪r, U x⟫|) := by
    simpa only [Real.norm_eq_abs] using hinner.norm
  exact (hU.norm.pow_const 2).add habs

theorem measurable_eulerTiltExponent (τ : ℂ) (Δ : EuclideanSpace ℂ ι)
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) :
    Measurable (fun x => eulerTiltExponent τ Δ r (U x)) := by
  have hdot : Measurable (fun x => complexBilinearRealDot Δ (U x)) := by
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hU).complex_ofReal)
  have hinner : Measurable (fun x => ⟪r, U x⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hU
  unfold eulerTiltExponent
  fun_prop

/-- The actual exponent has a genuine L² perturbation on the explicit common polydomain. -/
theorem memLp_eulerTiltWeight_sub_one [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    MemLp (fun x => Complex.exp (eulerTiltExponent τ Δ r (U x)) - 1) 2 μ := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  exact memLp_cexp_sub_one_local_scaled (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (measurable_eulerTiltExponent τ Δ r hU)
    (by positivity : 0 ≤ 9 * ‖τ‖) (by positivity : 0 ≤ 3 * ‖Δ‖) hK hc
    (fun x => norm_eulerTiltExponent_le hτone Δ r (U x)) hexp (by linarith)

/-- Actual scalar likelihood and partition control for the Euler-offset formula. -/
theorem eulerTilt_partition_control [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => Complex.exp (eulerTiltExponent τ Δ r (U x))) μ ∧
      1 / 2 ≤ ‖partition μ (fun x => Complex.exp (eulerTiltExponent τ Δ r (U x)))‖ ∧
      partition μ (fun x => Complex.exp (eulerTiltExponent τ Δ r (U x))) ≠ 0 ∧
      (∫ x, normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent τ Δ r (U y))) x ∂μ) = 1 := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  exact localTilt_partition_control_scaled (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (measurable_eulerTiltExponent τ Δ r hU)
    (by positivity : 0 ≤ 9 * ‖τ‖) (by positivity : 0 ≤ 3 * ‖Δ‖) hK hc
    (fun x => norm_eulerTiltExponent_le hτone Δ r (U x)) hexp hmoment (by linarith)

/-- Explicit L² likelihood perturbation at the actual time/spatial parameter scales. -/
theorem integral_sq_norm_eulerTiltWeight_sub_one_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, ‖Complex.exp (eulerTiltExponent τ Δ r (U x)) - 1‖ ^ 2 ∂μ) ≤
      1024 * ((9 * ‖τ‖) ^ 2 * K ^ 2 / c ^ 2 + (3 * ‖Δ‖) ^ 2 * K / c) := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  exact integral_sq_norm_cexp_sub_one_le_local_scaled (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (measurable_eulerTiltExponent τ Δ r hU)
    (by positivity : 0 ≤ 9 * ‖τ‖) (by positivity : 0 ≤ 3 * ‖Δ‖) hK hc
    (fun x => norm_eulerTiltExponent_le hτone Δ r (U x)) hexp hmoment (by linarith)

/-- The source exponential moment implies genuine square-integrability of the signal. -/
theorem memLp_eulerTilt_signal_two (r : EuclideanSpace ℝ ι) (hU : Measurable U) {c : ℝ}
    (hc : 0 < c) (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    MemLp U 2 μ := by
  have hΘ : Integrable (fun x => eulerTiltStatistic r (U x)) μ := by
    have h := integrable_rpow_of_exponential (measurable_eulerTiltStatistic r hU)
      (fun x => eulerTiltStatistic_nonneg r (U x)) (p := 1) (by norm_num) hc hexp
    simpa only [Real.rpow_one] using h
  have hnormsq : Integrable (fun x => ‖U x‖ ^ 2) μ := by
    apply hΘ.mono' (hU.norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (abs_nonneg _))
  apply (integrable_norm_rpow_iff hU.aestronglyMeasurable (p := (2 : ENNReal))
    (by norm_num) (by norm_num)).mp
  simpa using hnormsq

/-- A dimension-free second-moment bound derived from the source exponential moment. -/
theorem integral_norm_sq_eulerTilt_signal_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, ‖U x‖ ^ 2 ∂μ) ≤ 4 * K / c := by
  have h := integral_rpow_mul_exp_le_split (measurable_const.mul (measurable_eulerTiltStatistic r hU))
    (fun x => mul_nonneg hc.le (eulerTiltStatistic_nonneg r (U x)))
    (p := 1) (a := 1 / 2) (b := 0) (R := 2 * K) (K := K)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by simpa using hexp) (by simpa using hmoment)
  have hΘ : Integrable (fun x => eulerTiltStatistic r (U x)) μ := by
    have h' := integrable_rpow_of_exponential (measurable_eulerTiltStatistic r hU)
      (fun x => eulerTiltStatistic_nonneg r (U x)) (p := 1) (by norm_num) hc hexp
    simpa only [Real.rpow_one] using h'
  have hThetaBound : (∫ x, eulerTiltStatistic r (U x) ∂μ) ≤ 4 * K / c := by
    simp only [zero_mul, Real.exp_zero, mul_one, Real.rpow_one] at h
    have heq : K - (1 / 2) * (2 * K) = 0 := by ring
    rw [heq, Real.exp_zero, mul_one] at h
    change (∫ x, c * eulerTiltStatistic r (U x) ∂μ) ≤ 2 * K + momentFactor 1 (1 / 2) at h
    rw [integral_const_mul] at h
    norm_num [momentFactor] at h
    apply (le_div_iff₀ hc).mpr
    nlinarith
  have hnormsq : Integrable (fun x => ‖U x‖ ^ 2) μ := by
    apply hΘ.mono' (hU.norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (abs_nonneg _))
  exact (integral_mono hnormsq hΘ (fun x => le_add_of_nonneg_right (abs_nonneg _))).trans hThetaBound

/-- Genuine normalized complexified signal integrability under the actual Euler tilt. -/
theorem integrable_normalized_eulerTilt_signal [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent τ Δ r (U y))) x •
        realEuclideanComplexification (U x)) μ := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  exact integrable_normalized_localTilt_smul_scaled (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (measurable_eulerTiltExponent τ Δ r hU)
    (by positivity : 0 ≤ 9 * ‖τ‖) (by positivity : 0 ≤ 3 * ‖Δ‖) hK hc
    (fun x => norm_eulerTiltExponent_le hτone Δ r (U x)) hexp (by linarith)
    (memLp_realEuclideanComplexification (memLp_eulerTilt_signal_two r hU hc hexp))

/-- The actual centered Euler-tilt mean has the source's time and spatial scales. -/
theorem norm_mean_eulerTilt_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {τ : ℂ} {Δ : EuclideanSpace ℂ ι} {K c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖τ‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K)
    (hcenter : (∫ x, U x ∂μ) = 0) :
    ‖∫ x, normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent τ Δ r (U y))) x •
        realEuclideanComplexification (U x) ∂μ‖ ≤
      1152 / (c * Real.sqrt c) * ‖τ‖ * K * Real.sqrt K + 384 / c * ‖Δ‖ * K := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  have h := norm_integral_centered_localTilt_real_le_scaled (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (measurable_eulerTiltExponent τ Δ r hU)
    (by positivity : 0 ≤ 9 * ‖τ‖) (by positivity : 0 ≤ 3 * ‖Δ‖) hK hc
    (fun x => norm_eulerTiltExponent_le hτone Δ r (U x)) hexp hmoment (by linarith)
    (memLp_eulerTilt_signal_two r hU hc hexp) hcenter
  have hbound := integral_norm_sq_eulerTilt_signal_le r hU hK hc hexp hmoment
  have hsqrt : Real.sqrt (4 * K / c) = 2 * Real.sqrt K / Real.sqrt c := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 4 * K) c, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) K]
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hfour]
  apply h.trans
  calc
    _ ≤ 64 * (((9 * ‖τ‖) / c) * K + ((3 * ‖Δ‖) / Real.sqrt c) * Real.sqrt K) *
        Real.sqrt (4 * K / c) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (by positivity)
    _ = _ := by
      rw [hsqrt]
      have hsK := Real.sq_sqrt (show 0 ≤ K by linarith)
      have hsc := Real.sq_sqrt hc.le
      have hcne := hc.ne'
      have hrootne := (Real.sqrt_pos.mpr hc).ne'
      field_simp
      ring_nf
      rw [hsK, hsc]

end SqrtDiffusion.Posterior
