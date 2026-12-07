import SqrtDiffusion.Posterior.GaussianTraceBounds

/-! # Actual Gaussian transfer for the direct trace numerator -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussianMehler_bounded_traceNumerator (t ρ : ℝ) (ht : t ≠ 0) (hρne : ρ ≠ 0)
    (hρ : |ρ| ≤ 1) (U : Ω → EuclideanSpace ℝ ι) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    gaussianMehler ρ (gaussianWeightedTraceNumerator μ t w U) =
      fun g => ρ ^ 2 * gaussianWeightedTraceNumerator μ (t * ρ) w U g := by
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hrot : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  funext g
  exact integral_bounded_gaussianWeightedTraceNumerator_mehler t ρ _ ht hρne hrot g U w
    hUmeas hwmeas R W hR hW hUbound hwbound

theorem gaussianTraceNumerator_hypercontractive (t ρ p : ℝ) (ht : t ≠ 0) (hρne : ρ ≠ 0)
    (hp : 2 ≤ p) (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedTraceNumerator μ (t * ρ) w U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianWeightedTraceNumerator μ (t * ρ) w U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((ρ ^ 2)⁻¹) *
        eLpNorm (gaussianWeightedTraceNumerator μ t w U) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_bounded_gaussianWeightedTraceNumerator t ht U w hUmeas hwmeas R W hR hW hUbound hwbound)
  have heq : (ρ ^ 2)⁻¹ • gaussianMehler ρ (gaussianWeightedTraceNumerator μ t w U) =
      gaussianWeightedTraceNumerator μ (t * ρ) w U := by
    rw [gaussianMehler_bounded_traceNumerator t ρ ht hρne hρ U w hUmeas hwmeas R W hR hW hUbound hwbound]
    funext g
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact h.1.const_smul _
  · calc
      _ = ‖(ρ ^ 2)⁻¹‖ₑ * eLpNorm (gaussianMehler ρ (gaussianWeightedTraceNumerator μ t w U))
          (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
        rw [← heq, eLpNorm_const_smul]
      _ ≤ _ := by
        rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ (ρ ^ 2)⁻¹)]
        gcongr
        exact h.2

theorem bounded_anchorTrace_lp (t p : ℝ) (ht : t ≠ 0) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) U)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) U)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (5 * p * L) := by
  let s := t * Real.sqrt (p - 1)
  let ρ := (Real.sqrt (p - 1))⁻¹
  have hq : 0 < p - 1 := by linarith
  have hroot : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 hq
  have hs : s ≠ 0 := mul_ne_zero ht hroot.ne'
  have hρne : ρ ≠ 0 := inv_ne_zero hroot.ne'
  have hρ : |ρ| ≤ 1 := by
    dsimp [ρ]
    rw [abs_of_pos (inv_pos.2 hroot)]
    exact (inv_le_one₀ hroot).2 (Real.one_le_sqrt.2 (by linarith))
  have hρp : (p - 1) * ρ ^ 2 ≤ 1 := by
    dsimp [ρ]
    rw [inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have hsρ : s * ρ = t := by
    dsimp [s, ρ]
    rw [mul_assoc, mul_inv_cancel₀ hroot.ne', mul_one]
  have hssq : s ^ 2 = t ^ 2 * (p - 1) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hq.le]
  have hat : t ^ 2 ≤ s ^ 2 := by
    rw [hssq]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ p - 1 by linarith) (sq_nonneg t)]
  have hasmall : t ^ 2 * R ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ p by linarith)
      (by positivity : 0 ≤ t ^ 2 * R ^ 2)
    nlinarith
  have hssmall : s ^ 2 * R ^ 2 ≤ 1 := by
    rw [hssq]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg R)]
  have hL2 := eLpNorm_two_anchorTraceNumerator_le (t ^ 2) s (sq_nonneg t) hat hs β U hUmeas
    R L hR hL hLR hβ hUbound hcenter hasmall hssmall hcov
  have hw := ae_anchorWeight_le_two (t ^ 2) (sq_nonneg t) β U R L hR hLR hβ hUbound hasmall
  have h := gaussianTraceNumerator_hypercontractive s ρ p hs hρne hp hρ hρp U _ hUmeas
    (by fun_prop) R 2 hR (by norm_num) hUbound hw
  rw [hsρ] at h
  have hrho : (ρ ^ 2)⁻¹ = p - 1 := by
    dsimp [ρ]
    rw [inv_pow, inv_inv, Real.sq_sqrt hq.le]
  rw [hrho] at h
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (p - 1) * ENNReal.ofReal (5 * L) := by gcongr
    _ = ENNReal.ofReal ((p - 1) * (5 * L)) := (ENNReal.ofReal_mul hq.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

theorem gaussian_div_lower_half_lp (N Z : EuclideanSpace ℝ ι → ℝ) (p : ℝ≥0∞)
    (hNmeas : Measurable N) (hZmeas : Measurable Z)
    (hN : MemLp N p (stdGaussian (EuclideanSpace ℝ ι)))
    (hZ : ∀ g, (1 / 2 : ℝ) ≤ Z g) :
    MemLp (fun g => N g / Z g) p (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => N g / Z g) p (stdGaussian (EuclideanSpace ℝ ι)) ≤
      2 * eLpNorm N p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hmeas : Measurable (fun g => N g / Z g) := by fun_prop
  have hbound : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖N g / Z g‖ ≤ 2 * ‖N g‖ := by
    filter_upwards [] with g
    have hpos : 0 < Z g := by linarith [hZ g]
    rw [norm_div, Real.norm_of_nonneg hpos.le]
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_le_mul_of_nonneg_left (hZ g) (norm_nonneg (N g))]
  have hi := (hN.const_smul (2 : ℝ)).mono hmeas.aestronglyMeasurable
    (by simpa only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hbound)
  refine ⟨hi, ?_⟩
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas.aestronglyMeasurable hbound p

theorem bounded_anchorTrace_quotient_even_lp (t p : ℝ) (ht : t ≠ 0) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (gaussianEvenPart (fun g =>
      gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ (t ^ 2) t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianEvenPart (fun g =>
      gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ (t ^ 2) t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (10 * p * L) := by
  let w := fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)
  let N := gaussianWeightedTraceNumerator μ t w U
  let Z := gaussianTiltPartition μ (t ^ 2) t β U
  have h := bounded_anchorTrace_lp t p ht hp β U hUmeas R L hR hL hLR hβ hUbound hcenter hsmall hcov
  have htsmall : t ^ 2 * R ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ p by linarith)
      (by positivity : 0 ≤ t ^ 2 * R ^ 2)
    nlinarith
  have hdiv := gaussian_div_lower_half_lp N Z (ENNReal.ofReal p)
    (measurable_gaussianWeightedTraceNumerator t U w hUmeas (by dsimp [w]; fun_prop))
    (measurable_gaussianWeightedNumerator t U w hUmeas (by dsimp [w]; fun_prop)) h.1
    (fun g => gaussianTiltPartition_lower_half _ t β U g hUmeas R hR hUbound hcenter htsmall)
  refine ⟨memLp_gaussianEvenPart _ _ hdiv.1, ?_⟩
  calc
    _ ≤ eLpNorm (fun g => N g / Z g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_gaussianEvenPart_le _ _ (ENNReal.one_le_ofReal.2 (by linarith)) hdiv.1.aestronglyMeasurable
    _ ≤ 2 * eLpNorm N (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hdiv.2
    _ ≤ 2 * ENNReal.ofReal (5 * p * L) := by
      gcongr
      exact h.2
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

theorem integral_norm_sq_bounds (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (_hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂μ ∧ (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ R ^ 2 := by
  have hi : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  refine ⟨integral_nonneg (fun ω => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∫ _ : Ω, R ^ 2 ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hUbound] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    _ = _ := by simp

theorem centered_norm_sq_observable (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Measurable (fun ω => ‖U ω‖ ^ 2 - ∫ ω', ‖U ω'‖ ^ 2 ∂μ) ∧
    (∀ᵐ ω ∂μ, |‖U ω‖ ^ 2 - ∫ ω', ‖U ω'‖ ^ 2 ∂μ| ≤ R ^ 2) ∧
    (∫ ω, (‖U ω‖ ^ 2 - ∫ ω', ‖U ω'‖ ^ 2 ∂μ) ∂μ) = 0 := by
  have hm := integral_norm_sq_bounds U hUmeas R hR hUbound
  have hi : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  refine ⟨by fun_prop, ?_, ?_⟩
  · filter_upwards [hUbound] with ω hω
    rw [abs_le]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hω 2
    constructor <;> nlinarith [sq_nonneg ‖U ω‖]
  · rw [integral_sub hi (integrable_const _)]
    simp

theorem gaussianTiltMean_trace_decomposition (a t : ℝ) (ht : t ≠ 0)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0) :
    ⟪g, gaussianTiltMean μ a t β U g⟫ / t - (∫ ω, ‖U ω‖ ^ 2 ∂μ) =
      gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (a * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ a t β U g +
      gaussianWeightedNumerator μ t (fun ω =>
        (‖U ω‖ ^ 2 - ∫ ω', ‖U ω'‖ ^ 2 ∂μ) * Real.exp (a * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ a t β U g := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  let m := ∫ ω, ‖U ω‖ ^ 2 ∂μ
  let f := fun ω => ‖U ω‖ ^ 2 - m
  let W := Real.exp (|a| * ‖β‖ * R)
  have hw := ae_abs_anchorWeight_le_exp a β U R hUbound
  have hW : 0 ≤ W := Real.exp_nonneg _
  have hf := centered_norm_sq_observable U hUmeas R hR hUbound
  have hwf : ∀ᵐ ω ∂μ, |f ω * w ω| ≤ R ^ 2 * W := by
    filter_upwards [hf.2.1, hw] with ω hf hw
    rw [abs_mul]
    exact mul_le_mul hf hw (abs_nonneg _) (sq_nonneg R)
  have hprojweight : ∀ᵐ ω ∂μ, |w ω * ⟪g, U ω⟫| ≤ W * (‖g‖ * R) := by
    filter_upwards [hw, hUbound] with ω hw hu
    rw [abs_mul]
    exact mul_le_mul hw ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (abs_nonneg _) hW
  have hiK := integrable_bounded_gaussianNumerator_section t g U w hUmeas (by dsimp [w]; fun_prop)
    R W hR hW hUbound hw
  have hiP := integrable_bounded_gaussianNumerator_section t g U (fun ω => w ω * ⟪g, U ω⟫)
    hUmeas (by dsimp [w]; fun_prop) R (W * (‖g‖ * R)) hR (by positivity) hUbound hprojweight
  have hiH := integrable_bounded_gaussianTraceNumerator_section t g U w hUmeas (by dsimp [w]; fun_prop)
    R W hR hW hUbound hw
  have hiF := integrable_bounded_gaussianNumerator_section t g U (fun ω => f ω * w ω)
    hUmeas (by dsimp [f, w]; fun_prop) R (R ^ 2 * W) hR (by positivity) hUbound hwf
  have hsum : gaussianWeightedTraceNumerator μ t w U g +
      gaussianWeightedNumerator μ t (fun ω => f ω * w ω) U g =
      gaussianWeightedNumerator μ t (fun ω => w ω * ⟪g, U ω⟫) U g / t -
        m * gaussianTiltPartition μ a t β U g := by
    unfold gaussianWeightedTraceNumerator gaussianWeightedNumerator
    rw [← integral_add (f := fun ω => w ω * gaussianTraceExponential t g (U ω))
      (g := fun ω => (f ω * w ω) * gaussianExponential t g (U ω)) hiH hiF]
    have heq (ω : Ω) : w ω * gaussianTraceExponential t g (U ω) +
        (f ω * w ω) * gaussianExponential t g (U ω) =
        ((w ω * ⟪g, U ω⟫) * gaussianExponential t g (U ω)) / t -
          m * (w ω * gaussianExponential t g (U ω)) := by
      unfold gaussianTraceExponential
      rw [real_inner_comm g (U ω)]
      dsimp [f]
      ring
    simp_rw [heq]
    rw [integral_sub (f := fun ω => ((w ω * ⟪g, U ω⟫) * gaussianExponential t g (U ω)) / t)
      (g := fun ω => m * (w ω * gaussianExponential t g (U ω)))
      (hiP.div_const _) (hiK.const_mul _), integral_div, integral_const_mul]
    rfl
  rw [inner_gaussianTiltMean a t β U g g hUmeas R hR hUbound, ← add_div]
  change (gaussianWeightedNumerator μ t (fun ω => w ω * ⟪g, U ω⟫) U g /
      gaussianTiltPartition μ a t β U g) / t - m = _
  rw [hsum]
  have hZ := (gaussianTiltPartition_pos a t β U g hUmeas R hR hUbound hcenter).ne'
  field_simp

theorem gaussianEvenPart_inner_oddMean (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t m : ℝ) (g : EuclideanSpace ℝ ι) :
    gaussianEvenPart (fun x => ⟪x, M x⟫ / t - m) g =
      ⟪g, gaussianOddPart M g⟫ / t - m := by
  simp only [gaussianEvenPart, gaussianOddPart, inner_neg_left, inner_smul_right,
    inner_sub_right, smul_eq_mul]
  ring

theorem integral_norm_sq_eq_trace_secondMomentMatrix (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∫ ω, ‖U ω‖ ^ 2 ∂μ = ∑ i, secondMomentMatrix (μ := μ) U i i := by
  have heq (ω : Ω) : ‖U ω‖ ^ 2 = ∑ i, U ω i * U ω i := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
  simp_rw [heq]
  rw [integral_finsetSum]
  · rfl
  · intro i _
    exact integrable_coord_mul_of_bounded U hUmeas R hR hUbound i i

/-- The actual anchored mean's odd trace observable, proved without a divergence premise. -/
theorem bounded_gaussianTilt_trace_odd (t p : ℝ) (ht : t ≠ 0) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫ / t -
      ∫ ω, ‖U ω‖ ^ 2 ∂μ) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫ / t -
      ∫ ω, ‖U ω‖ ^ 2 ∂μ) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (64 * p * L) := by
  let w := fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)
  let m := ∫ ω, ‖U ω‖ ^ 2 ∂μ
  let f := fun ω => ‖U ω‖ ^ 2 - m
  let H := fun g => gaussianWeightedTraceNumerator μ t w U g / gaussianTiltPartition μ (t ^ 2) t β U g
  let Q := fun g => gaussianWeightedNumerator μ t (fun ω => f ω * w ω) U g /
    gaussianTiltPartition μ (t ^ 2) t β U g
  let M := gaussianTiltMean μ (t ^ 2) t β U
  have hH := bounded_anchorTrace_quotient_even_lp t p ht hp β U hUmeas R L hR hL hLR hβ
    hUbound hcenter hsmall hcov
  have hf := centered_norm_sq_observable U hUmeas R hR hUbound
  have hQ := bounded_gaussianTilt_even_scalar t p hp β U f hUmeas hf.1 R (R ^ 2) L
    hR (sq_nonneg R) hL hLR hβ hUbound hcenter hf.2.1 hf.2.2 hsmall hcov
  have hQbound : eLpNorm (gaussianEvenPart Q) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (36 * p * L) := by
    refine hQ.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 144 * L)
    have h2 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 36 * L)
    nlinarith
  have hdecomp : (fun g => ⟪g, M g⟫ / t - m) = H + Q := by
    funext g
    exact gaussianTiltMean_trace_decomposition (t ^ 2) t ht β U g hUmeas R hR hUbound hcenter
  have heq : (fun g => ⟪g, gaussianOddPart M g⟫ / t - m) = gaussianEvenPart H + gaussianEvenPart Q := by
    funext g
    rw [← gaussianEvenPart_inner_oddMean M t m g, hdecomp]
    simp only [gaussianEvenPart, Pi.add_apply, smul_eq_mul]
    ring
  rw [heq]
  refine ⟨hH.1.add hQ.1, ?_⟩
  calc
    _ ≤ eLpNorm (gaussianEvenPart H) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (gaussianEvenPart Q) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by linarith))
    _ ≤ ENNReal.ofReal (10 * p * L) + ENNReal.ofReal (36 * p * L) := add_le_add hH.2 hQbound
    _ = ENNReal.ofReal (46 * p * L) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The same trace bound written with the actual centered covariance matrix's diagonal sum. -/
theorem bounded_gaussianTilt_trace_odd_matrix (t p : ℝ) (ht : t ≠ 0) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫ / t -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫ / t -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (64 * p * L) := by
  have h := bounded_gaussianTilt_trace_odd t p ht hp β U hUmeas R L hR hL hLR hβ hUbound hcenter hsmall hcov
  rw [integral_norm_sq_eq_trace_secondMomentMatrix U hUmeas R hR hUbound] at h
  exact h

end SqrtDiffusion.Posterior
