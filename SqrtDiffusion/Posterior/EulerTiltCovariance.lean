import SqrtDiffusion.Posterior.EulerTiltWeightedDifferentiability
import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment

/-! Quantitative local covariance bounds from genuine Euler exponential moments. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → EuclideanSpace ℝ ι}

/-- Fourth moment integrability follows from the actual exponential moment. -/
theorem integrable_eulerTilt_signal_fourth (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => (‖U x‖ ^ 2) ^ 2) μ := by
  have hΘ := integrable_rpow_of_exponential (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (p := 2) (by norm_num) hc hexp
  apply hΘ.mono' ((hU.norm.pow_const 2).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_sq, Real.rpow_two]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2)

/-- The fourth-moment scale has no dimension or exponential-in-K loss. -/
theorem integral_eulerTilt_signal_fourth_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, (‖U x‖ ^ 2) ^ 2 ∂μ) ≤ 20 * K ^ 2 / c ^ 2 := by
  have h := integral_rpow_mul_exp_le_split (measurable_const.mul (measurable_eulerTiltStatistic r hU))
    (fun x => mul_nonneg hc.le (eulerTiltStatistic_nonneg r (U x)))
    (p := 2) (a := 1 / 2) (b := 0) (R := 2 * K) (K := K)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by simpa using hexp) (by simpa using hmoment)
  have hΘ := integrable_rpow_of_exponential (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (p := 2) (by norm_num) hc hexp
  have hΘ' : Integrable (fun x => (eulerTiltStatistic r (U x)) ^ 2) μ := by
    simpa only [Real.rpow_two] using hΘ
  have hThetaBound : (∫ x, (eulerTiltStatistic r (U x)) ^ 2 ∂μ) ≤ 20 * K ^ 2 / c ^ 2 := by
    simp only [zero_mul, Real.exp_zero, mul_one, Real.rpow_two] at h
    have heq : K - (1 / 2) * (2 * K) = 0 := by ring
    rw [heq, Real.exp_zero, mul_one] at h
    simp only [Pi.mul_apply, mul_pow] at h
    rw [integral_const_mul] at h
    norm_num [momentFactor] at h
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    nlinarith [sq_nonneg K]
  apply (integral_mono (integrable_eulerTilt_signal_fourth r hU hc hexp) hΘ' _).trans hThetaBound
  intro x
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2

/-- Normalized likelihoods have genuine L² membership. -/
theorem memLp_normalized_eulerTiltWeight [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι} (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    MemLp (normalizedDensity μ (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x)))) 2 μ :=
  memLp_normalizedDensity (memLp_of_memLp_sub_one
    (memLp_eulerTiltWeight_sub_one r hU hK hc hτ hΔ hexp))

/-- The common radius leaves a normalized likelihood perturbation of squared L² size at most 1/4. -/
theorem integral_sq_norm_normalized_eulerTiltWeight_sub_one_le_quarter [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι} (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, ‖normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x - 1‖ ^ 2 ∂μ) ≤ 1 / 4 := by
  have hs := (eulerTilt_commonRadius_parameters hK hc hτ hΔ).2
  let A := ((9 * ‖p.1‖) / c) * K
  let B := ((3 * ‖p.2‖) / Real.sqrt c) * Real.sqrt K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs' : A + B ≤ 1 / 128 := hs
  have hsumsq : A ^ 2 + B ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by nlinarith
  have heq : (9 * ‖p.1‖) ^ 2 * K ^ 2 / c ^ 2 + (3 * ‖p.2‖) ^ 2 * K / c = A ^ 2 + B ^ 2 := by
    dsimp [A, B]
    simp only [mul_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by linarith : 0 ≤ K)]
    ring
  have hraw := integral_sq_norm_eulerTiltWeight_sub_one_le r hU hK hc hτ hΔ hexp hmoment
  rw [heq] at hraw
  have hrawsmall : (∫ x, ‖Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) - 1‖ ^ 2 ∂μ) ≤ 1 / 16 := by
    nlinarith
  have hL2 := memLp_eulerTiltWeight_sub_one r hU hK hc hτ hΔ hexp
  have hsqrt : Real.sqrt (∫ x, ‖Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) - 1‖ ^ 2 ∂μ) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hnorm := integral_sq_norm_normalizedDensity_sub_one_le_four_of_sqrt hL2 hsqrt
  linarith

/-- The actual normalized weight has squared L² norm at most four. -/
theorem integral_sq_norm_normalized_eulerTiltWeight_le_four [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι} (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, ‖normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x‖ ^ 2 ∂μ) ≤ 4 := by
  let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
  have hH : MemLp H 2 μ := memLp_normalized_eulerTiltWeight r hU hK hc hτ hΔ hexp
  have hsub := hH.sub (memLp_const (1 : ℂ))
  have hiH := hH.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hisub := hsub.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have htri : ∀ x, ‖H x‖ ^ 2 ≤ 2 * ‖H x - 1‖ ^ 2 + 2 := by
    intro x
    have hh : ‖H x‖ ≤ ‖H x - 1‖ + 1 := by simpa using norm_add_le (H x - 1) (1 : ℂ)
    nlinarith [norm_nonneg (H x), norm_nonneg (H x - 1), sq_nonneg (‖H x - 1‖ - 1)]
  have hb := integral_mono hiH ((hisub.const_mul 2).add (integrable_const (2 : ℝ))) htri
  change (∫ x, ‖H x‖ ^ 2 ∂μ) ≤ (∫ x, 2 * ‖H x - 1‖ ^ 2 + 2 ∂μ) at hb
  have hi : Integrable (fun x => 2 * ‖H x - 1‖ ^ 2) μ := hisub.const_mul 2
  rw [integral_add hi (integrable_const (2 : ℝ)), integral_const_mul] at hb
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
  have hsmall := integral_sq_norm_normalized_eulerTiltWeight_sub_one_le_quarter r hU hK hc hτ hΔ hexp hmoment
  change (∫ x, ‖H x - 1‖ ^ 2 ∂μ) ≤ 1 / 4 at hsmall
  linarith

/-- An actual normalized L² weight and the fourth moment give covariance control, without a
mean-shift or covariance conclusion assumed as a premise. -/
theorem complex_covariance_le_of_eulerTilt_L2 [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {H : Ω → ℂ}
    (hH : Measurable H) (hHL2 : MemLp H 2 μ)
    (hHsq : (∫ x, ‖H x‖ ^ 2 ∂μ) ≤ 4) (hnorm : (∫ x, H x ∂μ) = 1)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => ‖H x‖ * ‖U x‖ ^ 2) μ ∧
    (∫ x, ‖H x‖ * ‖U x‖ ^ 2 ∂μ) ≤ 10 * K / c ∧
    (∑ i, ‖complexWeightedMean μ H U i‖ ^ 2) ≤ 20 * K / c ∧
    complexFrobeniusNorm (complexCenteredSecondMoment μ H U) ≤ 30 * K / c := by
  have hV : MemLp (fun x => ‖U x‖ ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq ((hU.norm.pow_const 2).aestronglyMeasurable)).2
      (integrable_eulerTilt_signal_fourth r hU hc hexp)
  have hradInt : Integrable (fun x => ‖H x‖ * ‖U x‖ ^ 2) μ := hHL2.norm.integrable_mul hV
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖H x‖) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hHL2.norm)
    (show MemLp (fun x => ‖U x‖ ^ 2) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hV)
  simp only [Real.norm_eq_abs, abs_norm, abs_sq, Real.rpow_two,
    ← Real.sqrt_eq_rpow] at hCS
  have hsqrtH : Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num; exact hHsq)
  have hfourth := integral_eulerTilt_signal_fourth_le r hU hK hc hexp hmoment
  have hsqrtU : Real.sqrt (∫ x, (‖U x‖ ^ 2) ^ 2 ∂μ) ≤ 5 * K / c := by
    apply (Real.sqrt_le_left (by positivity)).2
    apply hfourth.trans
    have heq : (5 * K / c) ^ 2 = 25 * K ^ 2 / c ^ 2 := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K]) (sq_nonneg c)
  have hrad : (∫ x, ‖H x‖ * ‖U x‖ ^ 2 ∂μ) ≤ 10 * K / c := by
    have h := hCS.trans (mul_le_mul hsqrtH hsqrtU (Real.sqrt_nonneg _) (by norm_num))
    exact h.trans_eq (by ring)
  have hmass : (∫ x, ‖H x‖ ∂μ) ≤ 2 := by
    have h := integral_norm_smul_le_sqrt hHL2 (memLp_const (1 : ℂ))
    have h' : (∫ x, ‖H x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ) := by simpa using h
    exact h'.trans hsqrtH
  have hcoords : ∀ i, Measurable (fun x => U x i) := fun i =>
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp hU
  have hseconds (i j : ι) : Integrable (fun x => ‖H x‖ * (U x i * U x j)) μ := by
    apply integrable_coordinate_product_of_weighted_norm_sq (fun x => ‖H x‖) U hH.norm hU _ i j
    simpa only [abs_norm] using hradInt
  have hmatrix : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖H x‖) U)) ≤ 10 * K / c := by
    have h := sqrt_frobeniusSq_realWeightedSecondMoment_le_integral (fun x => ‖H x‖) U hH.norm hU
      (by simpa only [abs_norm] using hradInt)
    have h' : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖H x‖) U)) ≤
        ∫ x, ‖H x‖ * ‖U x‖ ^ 2 ∂μ := by simpa only [abs_norm] using h
    exact h'.trans hrad
  have hmean := complexWeightedMean_sq_le_mass_mul_frobenius H U hH hcoords
    (hHL2.integrable (by norm_num)).norm hseconds
  have hmeanbound : (∑ i, ‖complexWeightedMean μ H U i‖ ^ 2) ≤ 20 * K / c := by
    have h := hmean.trans (mul_le_mul hmass hmatrix (Real.sqrt_nonneg _) (by norm_num))
    exact h.trans_eq (by ring)
  have hcenter := complexFrobeniusNorm_centered_le H U hH hcoords hseconds
    (hHL2.integrable (by norm_num))
    (integrable_complex_weighted_first_of_second H U hH hcoords
      (hHL2.integrable (by norm_num)).norm hseconds) hnorm
  exact ⟨hradInt, hrad, hmeanbound,
    (hcenter.trans (add_le_add hmatrix hmeanbound)).trans_eq (by ring)⟩

/-- The actual Euler normalized density discharges every premise of the local covariance bound. -/
theorem complex_covariance_normalized_eulerTilt_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι} (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
    Integrable (fun x => ‖H x‖ * ‖U x‖ ^ 2) μ ∧
    (∫ x, ‖H x‖ * ‖U x‖ ^ 2 ∂μ) ≤ 10 * K / c ∧
    (∑ i, ‖complexWeightedMean μ H U i‖ ^ 2) ≤ 20 * K / c ∧
    complexFrobeniusNorm (complexCenteredSecondMoment μ H U) ≤ 30 * K / c := by
  let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
  have hm : Measurable H := by
    apply (Complex.continuous_exp.measurable.comp (measurable_eulerTiltExponent p.1 p.2 r hU)).div_const
  have hHL2 := memLp_normalized_eulerTiltWeight r hU hK hc hτ hΔ hexp
  have hs := integral_sq_norm_normalized_eulerTiltWeight_le_four r hU hK hc hτ hΔ hexp hmoment
  have hn := (eulerTilt_partition_control r hU hK hc hτ hΔ hexp hmoment).2.2.2
  exact complex_covariance_le_of_eulerTilt_L2 r hU hm hHL2 hs hn hK hc hexp hmoment

omit [Fintype ι] in
/-- Scaling the centered fluctuation by the actual time scale produces the bilinear v² factor. -/
theorem integral_scaled_complex_centered_secondMoment (v : ℂ) (H : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (i j : ι) :
    (∫ x, H x * (v * (U x i : ℂ) - v * complexWeightedMean μ H U i) *
      (v * (U x j : ℂ) - v * complexWeightedMean μ H U j) ∂μ) =
      v ^ 2 * complexCenteredSecondMoment μ H U i j := by
  have heq : (fun x => H x * (v * (U x i : ℂ) - v * complexWeightedMean μ H U i) *
      (v * (U x j : ℂ) - v * complexWeightedMean μ H U j)) =
      fun x => v ^ 2 * (H x * ((U x i : ℂ) - complexWeightedMean μ H U i) *
        ((U x j : ℂ) - complexWeightedMean μ H U j)) := by funext x; ring
  rw [heq, integral_const_mul]
  rfl

/-- The actual scaled bilinear covariance has bound 270K/c, using ‖exp τ‖²≤9. -/
theorem complex_covariance_scaled_normalized_eulerTilt_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι} (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
    complexFrobeniusNorm (fun i j => ∫ x, H x *
      (Complex.exp p.1 * (U x i : ℂ) - Complex.exp p.1 * complexWeightedMean μ H U i) *
      (Complex.exp p.1 * (U x j : ℂ) - Complex.exp p.1 * complexWeightedMean μ H U j) ∂μ) ≤ 270 * K / c := by
  let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
  have hcov := (complex_covariance_normalized_eulerTilt_le r hU hK hc hτ hΔ hexp hmoment).2.2.2
  have hv := norm_cexp_le_three_of_norm_le_one (eulerTilt_commonRadius_parameters hK hc hτ hΔ).1
  have hv2 : ‖(Complex.exp p.1) ^ 2‖ ≤ 9 := by rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp p.1)]
  simp_rw [integral_scaled_complex_centered_secondMoment]
  rw [complexFrobeniusNorm_const_mul]
  have h := mul_le_mul hv2 hcov (Real.sqrt_nonneg _) (by norm_num)
  exact h.trans_eq (by ring)

end SqrtDiffusion.Posterior
