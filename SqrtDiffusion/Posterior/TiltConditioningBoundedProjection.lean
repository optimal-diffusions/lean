import SqrtDiffusion.Posterior.TiltConditioningGaussianProjection
import SqrtDiffusion.Posterior.TiltConditioningJointMoment
import SqrtDiffusion.Posterior.TiltConditioningMeanSupport

/-! # Actual dimension-free Gaussian projection of a bounded likelihood mean -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Actual joint Gaussian integration and probability averaging control the
projection numerator. The support hypothesis is only almost everywhere. -/
theorem bounded_gaussianProjection_numerator_memLp_bound (t p : ℝ) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    MemLp (fun g => ∫ ω, ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω, ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * R * Real.exp (t ^ 2 * (2 * p - 1) * R ^ 2 / 2 + t ^ 2 * ‖β‖ * R)) := by
  let F := fun z : EuclideanSpace ℝ ι × Ω => ⟪z.1, U z.2⟫ * tiltConditioningLikelihoodWeight t β z.1 (U z.2)
  let C := Real.sqrt (2 * p) * R * Real.exp (t ^ 2 * (2 * p - 1) * R ^ 2 / 2 + t ^ 2 * ‖β‖ * R)
  let L := fun ω => ∫ g, ‖F (g, ω)‖ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)
  have hp0 : 0 < p := by linarith
  have hpminus : 0 ≤ 2 * p - 1 := by linarith
  have hmF : Measurable F := by dsimp [F]; unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop
  have hmL : Measurable L := (hmF.norm.pow_const p).stronglyMeasurable.integral_prod_left'.measurable
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCp : C ^ p = (Real.sqrt (2 * p) * R) ^ p *
      Real.exp (t ^ 2 * p * (2 * p - 1) * R ^ 2 / 2 + t ^ 2 * p * ‖β‖ * R) := by
    dsimp [C]
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have hLb : ∀ᵐ ω ∂μ, L ω ≤ C ^ p := by
    filter_upwards [hbound] with ω hω
    apply (integral_norm_rpow_tiltConditioningGaussianProjection_le t p hp β (U ω)).2.trans
    rw [hCp]
    have hin : ⟪β, U ω⟫ ≤ ‖β‖ * R :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    have hn2 : ‖U ω‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (U ω)]
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _)) hp0.le
    · apply Real.exp_le_exp.mpr
      have hn := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ t ^ 2 * p * (2 * p - 1) / 2 by positivity)
      have hl := mul_le_mul_of_nonneg_left hin (show 0 ≤ t ^ 2 * p by positivity)
      nlinarith
    · exact Real.exp_nonneg _
    · exact Real.rpow_nonneg (by positivity) _
  have hiL : Integrable L μ := (integrable_const (C ^ p)).mono' hmL.aestronglyMeasurable (hLb.mono fun ω hω => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p)]
    exact hω)
  have hiBound : (∫ ω, L ω ∂μ) ≤ C ^ p := by
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using integral_mono_ae hiL (integrable_const (C ^ p)) hLb
  have hj := joint_memLp_bound_of_gaussian_sections F hmF p C hp0 hC L hiL
    (fun ω => (integral_norm_rpow_tiltConditioningGaussianProjection_le t p hp β (U ω)).1)
    (fun _ => le_rfl) hiBound
  have hiU : Integrable U μ := (MemLp.of_bound hU.aestronglyMeasurable R hbound (p := 1)).integrable (by norm_num)
  have hs (g : EuclideanSpace ℝ ι) : Integrable (fun ω => F (g, ω)) (μ.restrict Set.univ) := by
    have h := (integrable_tiltConditioningLikelihood_signal_section t β g U hU hiU).const_inner (𝕜 := ℝ) g
    simp only [inner_smul_right] at h
    simpa only [IntegrableOn, F, mul_comm] using h.integrableOn (s := Set.univ)
  have h := restricted_integral_memLp_bound Set.univ F hmF p (by linarith) hs (by simpa only [Measure.restrict_univ] using hj.1)
  simp only [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, one_mul] at h
  exact ⟨h.1, h.2.trans hj.2⟩


/-- Centering supplies the inverse partition; the full Gaussian projection of
this actual bounded normalized mean has a dimension-free Lp bound. -/
theorem bounded_gaussianProjection_mean_memLp_bound (t p : ℝ) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * R * Real.exp (t ^ 2 * p * R ^ 2 + t ^ 2 * ‖β‖ * R)) := by
  let A := fun g => (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹
  let N := fun g => ∫ ω, ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let J := Real.exp (t ^ 2 * R ^ 2 / 2)
  have hiU : Integrable U μ := (MemLp.of_bound hU.aestronglyMeasurable R hbound (p := 1)).integrable (by norm_num)
  have hb2 : ∀ᵐ ω ∂μ, ‖‖U ω‖ ^ 2‖ ≤ R ^ 2 := hbound.mono fun ω hω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (U ω)]
  have hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ := (MemLp.of_bound (by fun_prop) (R ^ 2) hb2 (p := 1)).integrable (by norm_num)
  have hsecond : (∫ ω, ‖U ω‖ ^ 2 ∂μ) ≤ R ^ 2 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hi2 (integrable_const (R ^ 2)) (hb2.mono fun ω hω => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hω)
  have hmA : AEStronglyMeasurable A (stdGaussian (EuclideanSpace ℝ ι)) :=
    (measurable_gaussianWeightedNumerator t U (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop)).inv.aestronglyMeasurable
  have hbA : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖A g‖ ≤ J := Filter.Eventually.of_forall fun g => by
    have h := gaussianTiltPartition_unbounded_anchor_inv_le t β g U hU hiU hi2 hcenter
    rw [Real.norm_of_nonneg h.1]
    apply h.2.trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hsecond (show 0 ≤ t ^ 2 / 2 by positivity)]
  have hAinf : MemLp A ∞ (stdGaussian (EuclideanSpace ℝ ι)) := MemLp.of_bound hmA J hbA
  have hAlp : eLpNorm A ∞ (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal J := by
    simpa only [eLpNorm_exponent_top hmA] using eLpNormEssSup_le_of_ae_bound hbA
  have hN := bounded_gaussianProjection_numerator_memLp_bound t p hp β U hU R hR hbound
  have hAll : MemLp (fun g => A g * N g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hAinf.mul hN.1
  have heq : (fun g => A g * N g) = (fun g => ⟪g, gaussianTiltMean μ (t ^ 2) t β U g⟫) := by
    funext g
    have hiN := integrable_bounded_weighted_gaussianVector_section t g U
      (fun ω => Real.exp (t ^ 2 * ⟪β, U ω⟫)) hU (by fun_prop) R
      (Real.exp (|t ^ 2| * ‖β‖ * R)) hR (Real.exp_nonneg _) hbound
      (ae_abs_anchorWeight_le_exp (t ^ 2) β U R hbound)
    unfold gaussianTiltMean
    rw [inner_smul_right, ← integral_inner hiN g]
    simp only [inner_smul_right]
    dsimp [A, N, tiltConditioningLikelihoodWeight]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    ring
  refine ⟨heq ▸ hAll, ?_⟩
  rw [← heq]
  have hb := eLpNorm_smul_le_mul_eLpNorm (p := ∞) (q := ENNReal.ofReal p) (r := ENNReal.ofReal p) hmA hN.1.aestronglyMeasurable
  simp only [smul_eq_mul] at hb
  apply hb.trans
  apply (mul_le_mul hAlp hN.2 (zero_le) (zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring


/-- The full projection of the actual restricted mean includes its conditional
mean shift. This is the denominator-product input for Gaussian trace errors. -/
theorem gaussianProjection_tiltConditioningMean_memLp_bound (t p : ℝ) (hp : 2 ≤ p)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    MemLp (fun g => ⟪g, gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * ‖tiltConditioningMean μ r U R‖ +
        2 * R * Real.sqrt (2 * p) * Real.exp (4 * t ^ 2 * p * R ^ 2 +
          2 * t ^ 2 * R * ‖β - tiltConditioningMean μ r U R‖)) := by
  let ν := tiltConditioningLaw μ r U R
  let m := tiltConditioningMean μ r U R
  let V := tiltConditioningCenteredSignal μ r U R
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hV : Measurable V := measurable_tiltConditioningCenteredSignal (μ := μ) r U hU R
  have hm := norm_tiltConditioningMean_le_radius (μ := μ) r U hU R hA
  have hVbound : ∀ᵐ ω ∂ν, ‖V ω‖ ≤ 2 * R :=
    (ae_tiltConditioningCenteredSignal_bounds (μ := μ) r U hU R).mono fun _ h => by
      have hn := h.1
      nlinarith
  have hVcenter := integral_tiltConditioningCenteredSignal (μ := μ) r U hU R hA
  have hM := bounded_gaussianProjection_mean_memLp_bound (μ := ν) t p hp (β - m) V hV
    (2 * R) (by positivity) hVbound hVcenter
  have hscalar := gaussianProjection_memLp_bound p hp m
  have heq : (fun g => ⟪m, g⟫ + ⟪g, gaussianTiltMean ν (t ^ 2) t (β - m) V g⟫) =
      (fun g => ⟪g, gaussianTiltMean ν (t ^ 2) t β U g⟫) := by
    funext g
    rw [gaussianTiltMean_tiltConditioning_recenter t β g r U hU R hR hA, inner_add_right, real_inner_comm m g]
  have hMem := hscalar.1.add hM.1
  change MemLp (fun g => ⟪m, g⟫ + ⟪g, gaussianTiltMean ν (t ^ 2) t (β - m) V g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) at hMem
  rw [heq] at hMem
  refine ⟨hMem, ?_⟩
  rw [← heq]
  have hb := eLpNorm_add_le (μ := stdGaussian (EuclideanSpace ℝ ι))
    (f := fun g => ⟪m, g⟫) (g := fun g => ⟪g, gaussianTiltMean ν (t ^ 2) t (β - m) V g⟫)
    (p := ENNReal.ofReal p) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
  apply hb.trans ((add_le_add hscalar.2 hM.2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt (p - 1) * ‖m‖ ≤ Real.sqrt (2 * p) * ‖m‖ := by gcongr; linarith
  have hterm : Real.sqrt (2 * p) * (2 * R) * Real.exp (t ^ 2 * p * (2 * R) ^ 2 + t ^ 2 * ‖β - m‖ * (2 * R)) =
      2 * R * Real.sqrt (2 * p) * Real.exp (4 * t ^ 2 * p * R ^ 2 + 2 * t ^ 2 * R * ‖β - m‖) := by
    have he : t ^ 2 * p * (2 * R) ^ 2 + t ^ 2 * ‖β - m‖ * (2 * R) =
        4 * t ^ 2 * p * R ^ 2 + 2 * t ^ 2 * R * ‖β - m‖ := by ring
    rw [he]
    ring
  rw [hterm]
  exact add_le_add hs le_rfl

end SqrtDiffusion.Posterior
