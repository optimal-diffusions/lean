import SqrtDiffusion.Posterior.EulerTiltDifferentiability

/-! Actual joint derivatives of weighted Euler moments in complete complex targets. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
  {U : Ω → EuclideanSpace ℝ ι}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- A genuine vector-valued weighted partition numerator. -/
def eulerTiltWeightedIntegral (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (V : Ω → E) (p : EulerTiltParameter ι) : E :=
  ∫ x, Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x ∂μ

/-- Weighted differentiation with the necessary actual weighted majorant stated explicitly. -/
theorem hasFDerivAt_eulerTiltWeightedIntegral [CompleteSpace E] (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {V : Ω → E} (hV : AEStronglyMeasurable V μ) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hmajor : Integrable (fun x =>
      (36 * (1 + eulerTiltStatistic r (U x)) * Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖V x‖) μ)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x) μ ∧
    Integrable (fun x => (eulerTiltWeightFDeriv p r (U x)).smulRight (V x)) μ ∧
    HasFDerivAt (eulerTiltWeightedIntegral μ U r V)
      (∫ x, (eulerTiltWeightFDeriv p r (U x)).smulRight (V x) ∂μ) p := by
  have hmeas (q : EulerTiltParameter ι) :
      AEStronglyMeasurable (fun x => Complex.exp (eulerTiltExponent q.1 q.2 r (U x)) • V x) μ :=
    ((Complex.continuous_exp.comp (continuous_eulerTiltExponent_signal q r)).comp_aestronglyMeasurable
      hU.aestronglyMeasurable).smul hV
  have hDmeas (q : EulerTiltParameter ι) :
      AEStronglyMeasurable (fun x => (eulerTiltWeightFDeriv q r (U x)).smulRight (V x)) μ :=
    (ContinuousLinearMap.smulRightL ℂ (EulerTiltParameter ι) E).continuous₂.comp_aestronglyMeasurable₂
      ((continuous_eulerTiltWeightFDeriv_signal q r).comp_aestronglyMeasurable hU.aestronglyMeasurable) hV
  have hbound (q : EulerTiltParameter ι) (hq : q ∈ eulerTiltWorkingDomain K c) (x : Ω) :
      ‖(eulerTiltWeightFDeriv q r (U x)).smulRight (V x)‖ ≤
        (36 * (1 + eulerTiltStatistic r (U x)) * Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖V x‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right
      (norm_eulerTiltWeightFDeriv_le q r (U x) hK hc hq.1.le hq.2.le) (norm_nonneg _)
  have hint : Integrable (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x) μ := by
    apply hmajor.mono' (hmeas p)
    exact Filter.Eventually.of_forall (fun x => by
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hΘ := eulerTiltStatistic_nonneg r (U x)
      exact (norm_cexp_eulerTiltExponent_le p r (U x) hK hc hp.1.le hp.2.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 36 * (1 + eulerTiltStatistic r (U x)))
          (Real.exp_nonneg _)))
  have hDint : Integrable (fun x => (eulerTiltWeightFDeriv p r (U x)).smulRight (V x)) μ :=
    hmajor.mono' (hDmeas p) (Filter.Eventually.of_forall (hbound p hp))
  refine ⟨hint, hDint, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (𝕜 := ℂ) (x₀ := p)
    (F := fun q x => Complex.exp (eulerTiltExponent q.1 q.2 r (U x)) • V x)
    (F' := fun q x => (eulerTiltWeightFDeriv q r (U x)).smulRight (V x))
    (s := eulerTiltWorkingDomain K c)
    (bound := fun x => (36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖V x‖)
    ((isOpen_eulerTiltWorkingDomain K c).mem_nhds hp)
    (Filter.Eventually.of_forall hmeas) hint (hDmeas p)
    (Filter.Eventually.of_forall (fun x q hq => hbound q hq x)) hmajor
  exact Filter.Eventually.of_forall (fun x q _ => (hasFDerivAt_eulerTiltWeight q r (U x)).smul_const (V x))

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Linear growth in the statistic suffices for the genuine weighted derivative majorant. -/
theorem integrable_eulerTilt_weighted_derivative_majorant (r : EuclideanSpace ℝ ι)
    (hU : Measurable U) {V : Ω → E} (hV : AEStronglyMeasurable V μ)
    {c a : ℝ} (hc : 0 < c) (_ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => (36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖V x‖) μ := by
  have hΘ := measurable_eulerTiltStatistic r hU
  have hnonneg := fun x => eulerTiltStatistic_nonneg r (U x)
  have hexp' : Integrable (fun x => Real.exp ((c / 4 + 3 * c / 4) * eulerTiltStatistic r (U x))) μ := by
    convert hexp using 1
    funext x
    congr 1
    ring
  have h₀ := integrable_rpow_mul_exp_of_exponential hΘ hnonneg (p := 0) (a := 3 * c / 4)
    (b := c / 4) (by norm_num) (by positivity) hexp'
  have h₁ := integrable_rpow_mul_exp_of_exponential hΘ hnonneg (p := 1) (a := 3 * c / 4)
    (b := c / 4) (by norm_num) (by positivity) hexp'
  have h₂ := integrable_rpow_mul_exp_of_exponential hΘ hnonneg (p := 2) (a := 3 * c / 4)
    (b := c / 4) (by norm_num) (by positivity) hexp'
  have hi : Integrable (fun x => 36 * a * (1 + eulerTiltStatistic r (U x)) ^ 2 *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) μ := by
    have hh := ((h₀.add (h₁.const_mul 2)).add h₂).const_mul (36 * a)
    convert hh using 1
    funext x
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two, one_mul, Pi.add_apply]
    ring
  apply hi.mono'
    ((((hΘ.aestronglyMeasurable.const_add 1).const_mul 36).mul
      (Real.continuous_exp.comp_aestronglyMeasurable (hΘ.aestronglyMeasurable.const_mul (c / 4)))).mul hV.norm)
  filter_upwards [hgrowth] with x hx
  have hΘ₀ := hnonneg x
  change ‖(36 * (1 + eulerTiltStatistic r (U x)) *
    Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖V x‖‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (Real.exp_nonneg _)) (norm_nonneg _))]
  calc
    _ ≤ (36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * (a * (1 + eulerTiltStatistic r (U x))) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

/-- Derived joint derivative for any observable of at most linear statistic growth. -/
theorem hasFDerivAt_eulerTiltWeightedIntegral_of_growth [CompleteSpace E]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {V : Ω → E}
    (hV : AEStronglyMeasurable V μ) {K c a : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x) μ ∧
    Integrable (fun x => (eulerTiltWeightFDeriv p r (U x)).smulRight (V x)) μ ∧
    HasFDerivAt (eulerTiltWeightedIntegral μ U r V)
      (∫ x, (eulerTiltWeightFDeriv p r (U x)).smulRight (V x) ∂μ) p :=
  hasFDerivAt_eulerTiltWeightedIntegral r hU hV hK hc
    (integrable_eulerTilt_weighted_derivative_majorant r hU hV hc ha hgrowth hexp) hp

omit [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)] in
/-- First moments satisfy the derived weighted-majorant hypothesis. -/
theorem eulerTilt_complexified_signal_growth (r U : EuclideanSpace ℝ ι) :
    ‖realEuclideanComplexification U‖ ≤ 1 + eulerTiltStatistic r U := by
  rw [realEuclideanComplexification.norm_map]
  unfold eulerTiltStatistic
  nlinarith [sq_nonneg (‖U‖ - 1), abs_nonneg ⟪r, U⟫]

omit [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)] in
/-- Coordinate products satisfy the same growth bound, without a dimension factor. -/
theorem eulerTilt_coordinate_product_growth (r U : EuclideanSpace ℝ ι) (i j : ι) :
    ‖((U i : ℂ) * (U j : ℂ))‖ ≤ 1 + eulerTiltStatistic r U := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  have hi : ‖U i‖ ≤ ‖U‖ := PiLp.norm_apply_le U i
  have hj : ‖U j‖ ≤ ‖U‖ := PiLp.norm_apply_le U j
  have hmul := mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
  have hΘ := abs_nonneg ⟪r, U⟫
  unfold eulerTiltStatistic
  nlinarith

/-- The normalized weighted moment, with the actual partition as denominator. -/
def eulerTiltNormalizedMoment (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (V : Ω → E) (p : EulerTiltParameter ι) : E :=
  (eulerTiltPartitionIntegral μ U r p)⁻¹ • eulerTiltWeightedIntegral μ U r V p

omit [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)] in
/-- Normalizing a genuinely integrable numerator gives the actual normalized density moment. -/
theorem eulerTiltNormalizedMoment_eq_integral [CompleteSpace E]
    (r : EuclideanSpace ℝ ι) (V : Ω → E) (p : EulerTiltParameter ι)
    (hint : Integrable (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x) μ) :
    Integrable (fun x => normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x • V x) μ ∧
    eulerTiltNormalizedMoment μ U r V p =
      ∫ x, normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x • V x ∂μ := by
  have hfun : (fun x => normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x • V x) =
      fun x => (eulerTiltPartitionIntegral μ U r p)⁻¹ •
        (Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) • V x) := by
    funext x
    simp only [normalizedDensity, partition, eulerTiltPartitionIntegral, div_eq_mul_inv,
      smul_smul]
    rw [mul_comm]
  rw [hfun]
  exact ⟨hint.smul _, (integral_smul _ _).symm⟩

/-- Actual quotient derivative; partition nonvanishing is derived from L04, not assumed. -/
theorem hasFDerivAt_eulerTiltNormalizedMoment [CompleteSpace E] [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {V : Ω → E}
    (hV : AEStronglyMeasurable V μ) {K c a : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y))) x • V x) μ ∧
    HasFDerivAt (eulerTiltNormalizedMoment μ U r V)
      ((eulerTiltPartitionIntegral μ U r p)⁻¹ •
        (∫ x, (eulerTiltWeightFDeriv p r (U x)).smulRight (V x) ∂μ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ (-((eulerTiltPartitionIntegral μ U r p) ^ 2)⁻¹)).comp
          (∫ x, eulerTiltWeightFDeriv p r (U x) ∂μ)).smulRight
            (eulerTiltWeightedIntegral μ U r V p)) p := by
  obtain ⟨hNint, _, hN⟩ := hasFDerivAt_eulerTiltWeightedIntegral_of_growth r hU hV hK hc ha hgrowth hexp hp
  have hZ := (hasFDerivAt_eulerTiltPartitionIntegral r hU hK hc hexp hp).2
  have hne : eulerTiltPartitionIntegral μ U r p ≠ 0 :=
    (eulerTilt_partition_control r hU hK hc hp.1.le hp.2.le hexp hmoment).2.2.1
  refine ⟨(eulerTiltNormalizedMoment_eq_integral r V p hNint).1, ?_⟩
  exact ((hasFDerivAt_inv hne).comp p hZ).smul hN

omit [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)] in
/-- Half of the working radii gives genuine neighborhood derivatives even at its boundary. -/
theorem mem_eulerTiltWorkingDomain_of_half_radius {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    {p : EulerTiltParameter ι}
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / (2 * K))
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / (2 * Real.sqrt K)) :
    p ∈ eulerTiltWorkingDomain K c := by
  have hR := eulerTiltCommonRadius_pos hc
  have hK₀ : 0 < K := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK₀
  constructor
  · exact hτ.trans_lt (div_lt_div_of_pos_left hR hK₀ (by linarith))
  · exact hΔ.trans_lt (div_lt_div_of_pos_left hR hsK (by linarith))

/-- Genuine joint holomorphy of normalized weighted moments throughout the open domain. -/
theorem differentiableOn_eulerTiltNormalizedMoment [CompleteSpace E] [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {V : Ω → E}
    (hV : AEStronglyMeasurable V μ) {K c a : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    DifferentiableOn ℂ (eulerTiltNormalizedMoment μ U r V) (eulerTiltWorkingDomain K c) := by
  intro p hp
  exact (hasFDerivAt_eulerTiltNormalizedMoment r hU hV hK hc ha hgrowth hexp hmoment hp).2.differentiableAt.differentiableWithinAt

/-- The signal first-moment derivative majorant follows from the actual exponential moment. -/
theorem integrable_eulerTilt_signal_derivative_majorant (r : EuclideanSpace ℝ ι)
    (hU : Measurable U) {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => (36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖realEuclideanComplexification (U x)‖) μ :=
  integrable_eulerTilt_weighted_derivative_majorant r hU
    (realEuclideanComplexification.continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    hc (a := 1) (by norm_num)
    (Filter.Eventually.of_forall (fun x => by simpa using eulerTilt_complexified_signal_growth r (U x))) hexp

/-- Coordinate second moments also have genuine integrable derivative majorants. -/
theorem integrable_eulerTilt_coordinate_product_derivative_majorant (r : EuclideanSpace ℝ ι)
    (hU : Measurable U) (i j : ι) {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => (36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) * ‖((U x i : ℂ) * (U x j : ℂ))‖) μ := by
  have hm : Measurable (fun x => ((U x i : ℂ) * (U x j : ℂ))) :=
    (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).comp hU).complex_ofReal.mul
      ((((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).measurable).comp hU).complex_ofReal)
  exact integrable_eulerTilt_weighted_derivative_majorant r hU hm.aestronglyMeasurable hc
    (a := 1) (by norm_num)
    (Filter.Eventually.of_forall (fun x => by simpa using eulerTilt_coordinate_product_growth r (U x) i j)) hexp

end SqrtDiffusion.Posterior
