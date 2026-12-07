import SqrtDiffusion.Posterior.GaussianTranslation

/-! # Anchored bounded Gaussian vector means and linear errors -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Matrix operator control retains the exact Frobenius norm. -/
theorem norm_gaussianMatrixLinearMap_le_frobenius (A : ι → ι → ℝ) (g : EuclideanSpace ℝ ι) :
    ‖gaussianMatrixLinearMap A g‖ ≤ Real.sqrt (frobeniusSq A) * ‖g‖ := by
  have hn : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
  have hsq : ‖gaussianMatrixLinearMap A g‖ ^ 2 ≤ frobeniusSq A * ‖g‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [gaussianMatrixLinearMap_apply]
    calc
      _ ≤ ∑ i, ‖WithLp.toLp 2 (A i)‖ ^ 2 * ‖g‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := abs_real_inner_le_norm (WithLp.toLp 2 (A i)) g
        nlinarith [mul_self_le_mul_self (abs_nonneg _) h, sq_abs ⟪WithLp.toLp 2 (A i), g⟫]
      _ = _ := by simp only [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]; rfl
  have hs : (Real.sqrt (frobeniusSq A) * ‖g‖) ^ 2 = frobeniusSq A * ‖g‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn]
  nlinarith [norm_nonneg (gaussianMatrixLinearMap A g),
    show 0 ≤ Real.sqrt (frobeniusSq A) * ‖g‖ by positivity]

omit [IsProbabilityMeasure μ] in
/-- Adding the actual anchor is exactly translation of the zero-anchor mean. -/
theorem gaussianTiltMean_eq_translated_likelihoodMean (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    gaussianTiltMean μ (t ^ 2) t β U g = gaussianVectorLikelihoodMean μ t U (t • β + g) := by
  have heq (u : EuclideanSpace ℝ ι) : Real.exp (t ^ 2 * ⟪β, u⟫) * gaussianExponential t g u =
      gaussianExponential t (t • β + g) u := by
    unfold gaussianExponential
    rw [← Real.exp_add, inner_add_right, inner_smul_right, real_inner_comm u β]
    congr 1
    ring
  simp only [gaussianTiltMean, gaussianVectorLikelihoodMean, gaussianTiltPartition,
    gaussianWeightedNumerator, gaussianVectorNumerator, zero_mul, Real.exp_zero, one_mul]
  simp_rw [heq]

omit [IsProbabilityMeasure μ] in
/-- Translation of the linear comparison adds the deterministic `t²Σβ` term. -/
theorem gaussianTiltMean_sub_linear_eq_translated (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    gaussianTiltMean μ (t ^ 2) t β U g - t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      (gaussianVectorLikelihoodMean μ t U (t • β + g) -
        t • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) (t • β + g)) +
      t ^ 2 • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) β := by
  rw [gaussianTiltMean_eq_translated_likelihoodMean]
  simp only [map_add, map_smul]
  module

/-- Translation gives the actual anchored bounded linear error, including
its deterministic covariance shift and true Gaussian Lᵖ membership. -/
theorem gaussianTiltMean_linear_error_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (4 * p - 1) * ρ ^ 2 ≤ 1)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hβ : ‖β‖ ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (fun g => gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U g -
      (t * ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U g -
        (t * ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (9 * t ^ 2 * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  let s := t * ρ
  let Cmat := secondMomentMatrix (μ := μ) U
  let L := Real.sqrt (frobeniusSq Cmat)
  let A := gaussianMatrixLinearMap Cmat
  let F := fun g => gaussianVectorLikelihoodMean μ s U g - s • A g
  let D := s ^ 2 • A β
  have hbase := gaussianVectorLikelihoodMean_linear_error_hypercontractive t ρ (2 * p) (by linarith)
    hρ (by nlinarith [hρp]) U hUmeas R hR hUbound hcenter hsmall
  have hshift := gaussianTranslation_memLp_bound (s • β) p (by linarith) hbase.1
  have heq : (fun g => gaussianTiltMean μ (s ^ 2) s β U g - s • A g) =
      (fun g => F (s • β + g)) + fun _ => D := by
    funext g
    exact gaussianTiltMean_sub_linear_eq_translated s β U g
  have hmem := hshift.1.add (memLp_const D)
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hs : s ^ 2 ≤ t ^ 2 := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_left hρsq (sq_nonneg t)]
  have hnorm : ‖s • β‖ ^ 2 ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hb : ‖β‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    calc
      _ ≤ t ^ 2 * R ^ 2 := mul_le_mul hs hb (sq_nonneg _) (sq_nonneg _)
      _ ≤ 1 := hsmall
  have he : Real.exp (‖s • β‖ ^ 2 / (2 * p)) ≤ 2 := by
    apply exp_le_two_of_le_half
    rw [div_le_iff₀ (by linarith : 0 < 2 * p)]
    nlinarith
  have hD : ‖D‖ ≤ t ^ 2 * R * L := by
    dsimp [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := norm_gaussianMatrixLinearMap_le_frobenius Cmat β
    calc
      _ ≤ s ^ 2 * (L * R) := mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left hβ (Real.sqrt_nonneg _))) (sq_nonneg _)
      _ ≤ t ^ 2 * (L * R) := mul_le_mul_of_nonneg_right hs (by dsimp [L]; positivity)
      _ = _ := by ring
  rw [heq]
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ eLpNorm (fun g => F (s • β + g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (fun _ : EuclideanSpace ℝ ι => D) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (4 * t ^ 2 * R * L) + ENNReal.ofReal (t ^ 2 * R * L) := by
      apply add_le_add
      · exact hshift.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) hbase.2)
      · rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
        simp only [measure_univ, ENNReal.one_rpow, mul_one]
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hD
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by dsimp [L]; positivity) (by dsimp [L]; positivity)]
      congr 1
      ring

/-- The bounded likelihood mean also admits the actual full-radius anchor,
with the covariance and precision factors retained after translation. -/
theorem gaussianTiltMean_hypercontractive_frobenius (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (2 * p - 1) * ρ ^ 2 ≤ 1)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hβ : ‖β‖ ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    MemLp (gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianTiltMean μ ((t * ρ) ^ 2) (t * ρ) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      4 * ENNReal.ofReal (Real.sqrt (2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  let s := t * ρ
  have hbase := gaussianVectorLikelihoodMean_hypercontractive_frobenius t ρ (2 * p) (by linarith)
    hρ hρp U hUmeas R hR hUbound hcenter hsmall
  have hshift := gaussianTranslation_memLp_bound (s • β) p (by linarith) hbase.1
  have heq : gaussianTiltMean μ (s ^ 2) s β U = fun g => gaussianVectorLikelihoodMean μ s U (s • β + g) := by
    funext g
    exact gaussianTiltMean_eq_translated_likelihoodMean s β U g
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, mul_self_le_mul_self (abs_nonneg ρ) hρ]
  have hnorm : ‖s • β‖ ^ 2 ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hb : ‖β‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    have hs : s ^ 2 ≤ t ^ 2 := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_left hρsq (sq_nonneg t)]
    exact (mul_le_mul hs hb (sq_nonneg _) (sq_nonneg _)).trans hsmall
  have hexp : Real.exp (‖s • β‖ ^ 2 / (2 * p)) ≤ 2 := by
    apply exp_le_two_of_le_half
    rw [div_le_iff₀ (by linarith : 0 < 2 * p)]
    nlinarith
  rw [heq]
  refine ⟨hshift.1, hshift.2.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal 2 * (2 * ENNReal.ofReal
        (Real.sqrt (2 * t ^ 2 * frobeniusSq (secondMomentMatrix (μ := μ) U)))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) hbase.2
    _ = _ := by norm_num only [ENNReal.ofReal_ofNat]; ring

end SqrtDiffusion.Posterior
