import SqrtDiffusion.Posterior.EulerTiltExponent
import SqrtDiffusion.Posterior.AnalyticExponentialIntegral

/-!
# Joint complex Fréchet differentiation of Euler tilts

The parameter space is genuinely multivariate. Scalar complex analytic APIs
will only be used for restrictions along scalar complex paths.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Time together with the complex spatial displacement. -/
abbrev EulerTiltParameter (ι : Type*) := ℂ × EuclideanSpace ℂ ι

/-- The full joint complex-linear derivative of the actual Euler exponent. -/
def eulerTiltExponentFDeriv (p : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι) :
    EulerTiltParameter ι →L[ℂ] ℂ :=
  (Complex.exp p.1 * (⟪r, U⟫ : ℂ) + Complex.exp p.1 * complexBilinearRealDot p.2 U -
    (Complex.exp p.1) ^ 2 * (‖U‖ ^ 2 : ℝ)) •
      ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ ι) +
    Complex.exp p.1 • ((complexBilinearRealDotCLM U).comp
      (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ ι)))

theorem eulerTiltExponentFDeriv_apply (p d : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponentFDeriv p r U d =
      d.1 * (Complex.exp p.1 * (⟪r, U⟫ : ℂ) + Complex.exp p.1 * complexBilinearRealDot p.2 U -
        (Complex.exp p.1) ^ 2 * (‖U‖ ^ 2 : ℝ)) +
      Complex.exp p.1 * complexBilinearRealDot d.2 U := by
  simp only [eulerTiltExponentFDeriv, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  change _ + Complex.exp p.1 * complexBilinearRealDot d.2 U = _
  ring

/-- The Euler exponent is genuinely jointly complex Fréchet differentiable at every parameter. -/
theorem hasFDerivAt_eulerTiltExponent (p : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun q : EulerTiltParameter ι => eulerTiltExponent q.1 q.2 r U)
      (eulerTiltExponentFDeriv p r U) p := by
  let fst : EulerTiltParameter ι →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ ι)
  let snd : EulerTiltParameter ι →L[ℂ] EuclideanSpace ℂ ι :=
    ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ ι)
  have hE := (Complex.hasDerivAt_exp p.1).comp_hasFDerivAt p fst.hasFDerivAt
  have hdot := (complexBilinearRealDotCLM U).hasFDerivAt.comp p snd.hasFDerivAt
  have h := (((hE.sub_const 1).mul_const (⟪r, U⟫ : ℂ)).add (hE.mul hdot)).sub
    (((hE.pow 2).sub_const 1).mul_const ((‖U‖ ^ 2 : ℝ) / (2 : ℂ)))
  (convert h using 1; try rfl)
  · funext q
    simp only [eulerTiltExponent, snd, Function.comp_def, ContinuousLinearMap.coe_snd',
      Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    change _ = (Complex.exp q.1 - 1) * (⟪r, U⟫ : ℂ) +
      Complex.exp q.1 * complexBilinearRealDot q.2 U -
        ((Complex.exp q.1) ^ 2 - 1) * ((‖U‖ ^ 2 : ℝ) / (2 : ℂ))
    ring
  · apply ContinuousLinearMap.ext
    intro d
    simp [eulerTiltExponentFDeriv, fst, snd, complexBilinearRealDotCLM]
    ring

/-- The joint derivative has a dimension-free bound by the source statistic. -/
theorem norm_eulerTiltExponentFDeriv_le (p : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι)
    (hτ : ‖p.1‖ ≤ 1) (hΔ : ‖p.2‖ ≤ 1) :
    ‖eulerTiltExponentFDeriv p r U‖ ≤ 18 * (1 + eulerTiltStatistic r U) := by
  let v := Complex.exp p.1
  let a : ℂ := v * (⟪r, U⟫ : ℂ) + v * complexBilinearRealDot p.2 U - v ^ 2 * (‖U‖ ^ 2 : ℝ)
  have hv : ‖v‖ ≤ 3 := norm_cexp_le_three_of_norm_le_one hτ
  have hv2 : ‖v ^ 2‖ ≤ 9 := by rw [norm_pow]; nlinarith [norm_nonneg v]
  have hdot : ‖complexBilinearRealDot p.2 U‖ ≤ ‖U‖ :=
    (norm_complexBilinearRealDot_le p.2 U).trans (by nlinarith [norm_nonneg U])
  have hlin : ‖v * (⟪r, U⟫ : ℂ)‖ ≤ 3 * |⟪r, U⟫| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hspace : ‖v * complexBilinearRealDot p.2 U‖ ≤ 3 * ‖U‖ := by
    rw [norm_mul]
    exact mul_le_mul hv hdot (norm_nonneg _) (by norm_num)
  have hquad : ‖v ^ 2 * (‖U‖ ^ 2 : ℝ)‖ ≤ 9 * ‖U‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
  have ha : ‖a‖ ≤ 3 * |⟪r, U⟫| + 3 * ‖U‖ + 9 * ‖U‖ ^ 2 := by
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hlin hspace) hquad)
  have hfactor : ‖a‖ + 3 * ‖U‖ ≤ 18 * (1 + eulerTiltStatistic r U) := by
    unfold eulerTiltStatistic
    nlinarith [sq_nonneg (‖U‖ - 1), sq_nonneg ‖U‖, abs_nonneg ⟪r, U⟫]
  have hΘ := eulerTiltStatistic_nonneg r U
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 18 * (1 + eulerTiltStatistic r U))
  intro d
  have hfst : ‖d.1‖ ≤ ‖d‖ := le_max_left _ _
  have hsnd : ‖d.2‖ ≤ ‖d‖ := le_max_right _ _
  rw [eulerTiltExponentFDeriv_apply]
  change ‖d.1 * a + v * complexBilinearRealDot d.2 U‖ ≤ _
  calc
    _ ≤ ‖d.1 * a‖ + ‖v * complexBilinearRealDot d.2 U‖ := norm_add_le _ _
    _ = ‖d.1‖ * ‖a‖ + ‖v‖ * ‖complexBilinearRealDot d.2 U‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖d‖ * ‖a‖ + 3 * (‖d‖ * ‖U‖) := add_le_add
      (mul_le_mul_of_nonneg_right hfst (norm_nonneg _))
      (mul_le_mul hv ((norm_complexBilinearRealDot_le d.2 U).trans
        (mul_le_mul_of_nonneg_right hsnd (norm_nonneg _))) (norm_nonneg _) (by norm_num))
    _ = (‖a‖ + 3 * ‖U‖) * ‖d‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

/-- The actual exponent leaves a uniform quarter-exponential margin on the working domain. -/
theorem norm_eulerTiltExponent_le_quarter_statistic (p : EulerTiltParameter ι)
    (r U : EuclideanSpace ℝ ι) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K) :
    ‖eulerTiltExponent p.1 p.2 r U‖ ≤ (c / 4) * eulerTiltStatistic r U + 1 / 2 := by
  obtain ⟨hτone, hsmall⟩ := eulerTilt_commonRadius_parameters hK hc hτ hΔ
  have hrootc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hrootK : 1 ≤ Real.sqrt K := by
    have hs := Real.sq_sqrt (show 0 ≤ K by linarith)
    nlinarith [Real.sqrt_nonneg K]
  have hA : 0 ≤ 9 * ‖p.1‖ / c := by positivity
  have hB : 0 ≤ 3 * ‖p.2‖ / Real.sqrt c := by positivity
  have hAsmall : 9 * ‖p.1‖ ≤ c / 128 := by
    have h : 9 * ‖p.1‖ / c ≤ 1 / 128 := by
      nlinarith [mul_nonneg hA (show 0 ≤ K - 1 by linarith),
        mul_nonneg hB (Real.sqrt_nonneg K)]
    have h' := (div_le_iff₀ hc).mp h
    nlinarith
  have hBsmall : 3 * ‖p.2‖ ≤ Real.sqrt c / 128 := by
    have h : 3 * ‖p.2‖ / Real.sqrt c ≤ 1 / 128 := by
      nlinarith [mul_nonneg hA (show 0 ≤ K by linarith),
        mul_nonneg hB (show 0 ≤ Real.sqrt K - 1 by linarith)]
    have h' := (div_le_iff₀ hrootc).mp h
    nlinarith
  have hBsq := mul_self_le_mul_self (by positivity : 0 ≤ 3 * ‖p.2‖) hBsmall
  have hBsqrt : (Real.sqrt c / 128) ^ 2 = c / 16384 := by
    rw [div_pow, Real.sq_sqrt hc.le]
    norm_num
  have hBbound : (3 * ‖p.2‖) ^ 2 / (c / 4) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < c / 4)).mpr
    have hb : (3 * ‖p.2‖) ^ 2 ≤ c / 16384 := by nlinarith [hBsqrt]
    nlinarith
  have hΘ := eulerTiltStatistic_nonneg r U
  have hYoung := two_mul_sqrt_le hΘ (by positivity : 0 < c / 4) (B := 3 * ‖p.2‖)
  have hAtheta := mul_le_mul_of_nonneg_right hAsmall hΘ
  have hNorm := norm_eulerTiltExponent_le hτone p.2 r U
  nlinarith

/-- The likelihood norm is uniformly dominated by a strict exponential slack. -/
theorem norm_cexp_eulerTiltExponent_le (p : EulerTiltParameter ι)
    (r U : EuclideanSpace ℝ ι) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K) :
    ‖Complex.exp (eulerTiltExponent p.1 p.2 r U)‖ ≤ 2 * Real.exp ((c / 4) * eulerTiltStatistic r U) := by
  have hbound := norm_eulerTiltExponent_le_quarter_statistic p r U hK hc hτ hΔ
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have heq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp ((c / 4) * eulerTiltStatistic r U + 1 / 2) :=
      Real.exp_le_exp.mpr (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hbound)
    _ = Real.exp (1 / 2) * Real.exp ((c / 4) * eulerTiltStatistic r U) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg _)

def eulerTiltWeightFDeriv (p : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι) :
    EulerTiltParameter ι →L[ℂ] ℂ :=
  Complex.exp (eulerTiltExponent p.1 p.2 r U) • eulerTiltExponentFDeriv p r U

theorem hasFDerivAt_eulerTiltWeight (p : EulerTiltParameter ι) (r U : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun q : EulerTiltParameter ι => Complex.exp (eulerTiltExponent q.1 q.2 r U))
      (eulerTiltWeightFDeriv p r U) p := by
  have h := (Complex.hasDerivAt_exp (eulerTiltExponent p.1 p.2 r U)).comp_hasFDerivAt p
    (hasFDerivAt_eulerTiltExponent p r U)
  (convert h using 1; try rfl)
  apply ContinuousLinearMap.ext
  intro d
  rfl

theorem norm_eulerTiltWeightFDeriv_le (p : EulerTiltParameter ι)
    (r U : EuclideanSpace ℝ ι) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K)
    (hΔ : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K) :
    ‖eulerTiltWeightFDeriv p r U‖ ≤
      36 * (1 + eulerTiltStatistic r U) * Real.exp ((c / 4) * eulerTiltStatistic r U) := by
  have hτone := (eulerTilt_commonRadius_parameters hK hc hτ hΔ).1
  have hrootK : 1 ≤ Real.sqrt K := by
    have hs := Real.sq_sqrt (show 0 ≤ K by linarith)
    nlinarith [Real.sqrt_nonneg K]
  have hΔone : ‖p.2‖ ≤ 1 := by
    have hrootKpos : 0 < Real.sqrt K := by linarith
    have h := (le_div_iff₀ hrootKpos).mp hΔ
    have hR := eulerTiltCommonRadius_le_one c
    nlinarith [norm_nonneg p.2]
  have hΘ := eulerTiltStatistic_nonneg r U
  rw [eulerTiltWeightFDeriv, norm_smul]
  have h := mul_le_mul (norm_cexp_eulerTiltExponent_le p r U hK hc hτ hΔ)
    (norm_eulerTiltExponentFDeriv_le p r U hτone hΔone) (norm_nonneg _)
    (by positivity : 0 ≤ 2 * Real.exp ((c / 4) * eulerTiltStatistic r U))
  exact h.trans_eq (by ring)

/-- The spatial derivative map depends continuously on the real signal. -/
theorem complexBilinearRealDotCLM_eq_sum (U : EuclideanSpace ℝ ι) :
    complexBilinearRealDotCLM U = ∑ i, (U i : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) i := by
  apply ContinuousLinearMap.ext
  intro Δ
  simp [complexBilinearRealDotCLM, complexBilinearRealDot, mul_comm]

theorem continuous_complexBilinearRealDotCLM :
    Continuous (fun U : EuclideanSpace ℝ ι => complexBilinearRealDotCLM U) := by
  have heq : (fun U : EuclideanSpace ℝ ι => complexBilinearRealDotCLM U) =
      fun U => ∑ i, (U i : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) i :=
    funext complexBilinearRealDotCLM_eq_sum
  rw [heq]
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).smul continuous_const

theorem continuous_complexBilinearRealDot_signal (Δ : EuclideanSpace ℂ ι) :
    Continuous (fun U : EuclideanSpace ℝ ι => complexBilinearRealDot Δ U) := by
  unfold complexBilinearRealDot
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

theorem continuous_eulerTiltExponent_signal (p : EulerTiltParameter ι) (r : EuclideanSpace ℝ ι) :
    Continuous (fun U : EuclideanSpace ℝ ι => eulerTiltExponent p.1 p.2 r U) := by
  have hdot := continuous_complexBilinearRealDot_signal p.2
  unfold eulerTiltExponent
  fun_prop

theorem continuous_eulerTiltExponentFDeriv_signal (p : EulerTiltParameter ι) (r : EuclideanSpace ℝ ι) :
    Continuous (fun U : EuclideanSpace ℝ ι => eulerTiltExponentFDeriv p r U) := by
  have hdot := continuous_complexBilinearRealDot_signal p.2
  have hmap := continuous_complexBilinearRealDotCLM (ι := ι)
  unfold eulerTiltExponentFDeriv
  fun_prop

theorem continuous_eulerTiltWeightFDeriv_signal (p : EulerTiltParameter ι) (r : EuclideanSpace ℝ ι) :
    Continuous (fun U : EuclideanSpace ℝ ι => eulerTiltWeightFDeriv p r U) :=
  (Complex.continuous_exp.comp (continuous_eulerTiltExponent_signal p r)).smul
    (continuous_eulerTiltExponentFDeriv_signal p r)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
  {U : Ω → EuclideanSpace ℝ ι}

/-- The quarter-exponential derivative majorant has a genuine integral. -/
theorem integrable_eulerTilt_derivative_majorant (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => 36 * (1 + eulerTiltStatistic r (U x)) *
      Real.exp ((c / 4) * eulerTiltStatistic r (U x))) μ := by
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
  have h := (h₀.add h₁).const_mul 36
  convert h using 1
  funext x
  simp only [Real.rpow_zero, Real.rpow_one, one_mul, Pi.add_apply]
  ring

/-- The open working polydomain; final closed parameter bounds can use half its radii. -/
def eulerTiltWorkingDomain (K c : ℝ) : Set (EulerTiltParameter ι) :=
  {p | ‖p.1‖ < eulerTiltCommonRadius c / K ∧ ‖p.2‖ < eulerTiltCommonRadius c / Real.sqrt K}

omit [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)] in
theorem isOpen_eulerTiltWorkingDomain (K c : ℝ) : IsOpen (eulerTiltWorkingDomain (ι := ι) K c) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- The actual joint-parameter partition integral. -/
def eulerTiltPartitionIntegral (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) : ℂ :=
  ∫ x, Complex.exp (eulerTiltExponent p.1 p.2 r (U x)) ∂μ

theorem integrable_eulerTiltWeight_working (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => Complex.exp (eulerTiltExponent p.1 p.2 r (U x))) μ := by
  apply (integrable_eulerTilt_derivative_majorant r hU hc hexp).mono'
    ((Complex.continuous_exp.comp (continuous_eulerTiltExponent_signal p r)).comp_aestronglyMeasurable
      hU.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by
    have hΘ := eulerTiltStatistic_nonneg r (U x)
    exact (norm_cexp_eulerTiltExponent_le p r (U x) hK hc hp.1.le hp.2.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 36 * (1 + eulerTiltStatistic r (U x)))
        (Real.exp_nonneg _)))

set_option maxHeartbeats 1000000 in
/-- Actual joint complex Fréchet derivative under the integral on the open working polydomain. -/
theorem hasFDerivAt_eulerTiltPartitionIntegral (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {p : EulerTiltParameter ι} (hp : p ∈ eulerTiltWorkingDomain K c) :
    Integrable (fun x => eulerTiltWeightFDeriv p r (U x)) μ ∧
      HasFDerivAt (eulerTiltPartitionIntegral μ U r)
        (∫ x, eulerTiltWeightFDeriv p r (U x) ∂μ) p := by
  have hmeas : AEStronglyMeasurable (fun x => eulerTiltWeightFDeriv p r (U x)) μ :=
    (continuous_eulerTiltWeightFDeriv_signal p r).comp_aestronglyMeasurable hU.aestronglyMeasurable
  have hbound := integrable_eulerTilt_derivative_majorant r hU hc hexp
  have hDInt : Integrable (fun x => eulerTiltWeightFDeriv p r (U x)) μ := by
    apply hbound.mono' hmeas
    exact Filter.Eventually.of_forall (fun x => norm_eulerTiltWeightFDeriv_le p r (U x) hK hc hp.1.le hp.2.le)
  refine ⟨hDInt, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (𝕜 := ℂ) (x₀ := p)
    (F := fun q x => Complex.exp (eulerTiltExponent q.1 q.2 r (U x)))
    (F' := fun q x => eulerTiltWeightFDeriv q r (U x))
    (s := eulerTiltWorkingDomain K c)
    (bound := fun x => 36 * (1 + eulerTiltStatistic r (U x)) * Real.exp ((c / 4) * eulerTiltStatistic r (U x)))
    ((isOpen_eulerTiltWorkingDomain K c).mem_nhds hp)
    (Filter.Eventually.of_forall (fun q =>
      (Complex.continuous_exp.comp (continuous_eulerTiltExponent_signal q r)).comp_aestronglyMeasurable
        hU.aestronglyMeasurable))
    (integrable_eulerTiltWeight_working r hU hK hc hexp hp) hmeas
    (Filter.Eventually.of_forall (fun x q hq => norm_eulerTiltWeightFDeriv_le q r (U x) hK hc hq.1.le hq.2.le))
    hbound
  exact Filter.Eventually.of_forall (fun x q _ => hasFDerivAt_eulerTiltWeight q r (U x))

theorem differentiableOn_eulerTiltPartitionIntegral (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    DifferentiableOn ℂ (eulerTiltPartitionIntegral μ U r) (eulerTiltWorkingDomain K c) := by
  intro p hp
  exact (hasFDerivAt_eulerTiltPartitionIntegral r hU hK hc hexp hp).2.differentiableAt.differentiableWithinAt

end SqrtDiffusion.Posterior
