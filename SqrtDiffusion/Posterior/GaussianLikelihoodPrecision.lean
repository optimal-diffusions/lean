import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood

/-! # Actual-precision consumers of the Gaussian likelihood mean estimates -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

private theorem likelihood_precision_parameters (a p R : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) :
    let t := Real.sqrt a * Real.sqrt (2 * p - 1)
    let ρ := 1 / Real.sqrt (2 * p - 1)
    |ρ| ≤ 1 ∧ (2 * p - 1) * ρ ^ 2 ≤ 1 ∧ t * ρ = Real.sqrt a ∧
      t ^ 2 = a * (2 * p - 1) ∧ t ^ 2 * R ^ 2 ≤ 1 / 2 ∧ |t| ≤ 2 * Real.sqrt (a * p) := by
  dsimp only
  have hn : 0 < 2 * p - 1 := by linarith
  have hspos : 0 < Real.sqrt (2 * p - 1) := Real.sqrt_pos.mpr hn
  have hs : 1 ≤ Real.sqrt (2 * p - 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 2 * p - 1 by linarith)
  have hρ : |1 / Real.sqrt (2 * p - 1)| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr hspos), div_le_iff₀ hspos]; linarith
  have hρp : (2 * p - 1) * (1 / Real.sqrt (2 * p - 1)) ^ 2 ≤ 1 := by
    rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
    rfl
  have htr : Real.sqrt a * Real.sqrt (2 * p - 1) * (1 / Real.sqrt (2 * p - 1)) = Real.sqrt a := by
    field_simp
  have ht : (Real.sqrt a * Real.sqrt (2 * p - 1)) ^ 2 = a * (2 * p - 1) := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hn.le]
  have htR : (Real.sqrt a * Real.sqrt (2 * p - 1)) ^ 2 * R ^ 2 ≤ 1 / 2 := by
    rw [ht]; nlinarith [mul_nonneg ha.le (sq_nonneg R)]
  have htp : |Real.sqrt a * Real.sqrt (2 * p - 1)| ≤ 2 * Real.sqrt (a * p) := by
    rw [abs_of_nonneg (by positivity)]
    have hap : 0 ≤ a * p := by positivity
    have hsq := Real.sq_sqrt hap
    have hnon : 0 ≤ Real.sqrt a * Real.sqrt (2 * p - 1) := by positivity
    have hle : (Real.sqrt a * Real.sqrt (2 * p - 1)) ^ 2 ≤ (2 * Real.sqrt (a * p)) ^ 2 := by
      rw [ht, mul_pow, hsq]
      nlinarith
    exact (sq_le_sq₀ hnon (by positivity)).mp hle
  exact ⟨hρ, hρp, htr, ht, htR, htp⟩

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The bounded actual likelihood mean has constant-eight `√(ap) ‖Σ‖_F` scale. -/
theorem gaussianTiltMean_bounded_likelihood_precision (a p : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hβ : ‖β‖ ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * R ^ 2 ≤ 1 / 4) :
    MemLp (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (8 * Real.sqrt (a * p) * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  let t := Real.sqrt a * Real.sqrt (2 * p - 1)
  let ρ := 1 / Real.sqrt (2 * p - 1)
  obtain ⟨hρ, hρp, htr, ht, htR, _⟩ := likelihood_precision_parameters a p R ha hp hsmall
  have h := gaussianTiltMean_hypercontractive_frobenius t ρ p hp hρ hρp β U hU
    R hR hβ hUbound hcenter (by linarith)
  rw [htr, Real.sq_sqrt ha.le] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  let F := frobeniusSq (secondMomentMatrix (μ := μ) U)
  have hF : 0 ≤ F := by dsimp [F]; unfold frobeniusSq; positivity
  have hs : Real.sqrt (2 * t ^ 2 * F) ≤ 2 * Real.sqrt (a * p) * Real.sqrt F := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [ht, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ a * p), Real.sq_sqrt hF]
    nlinarith [mul_nonneg ha.le hF]
  change 4 * Real.sqrt (2 * t ^ 2 * F) ≤ 8 * Real.sqrt (a * p) * Real.sqrt F
  nlinarith

/-- The unbounded actual likelihood mean retains `√(ap)` on both covariance and tail. -/
theorem gaussianTiltMean_unbounded_likelihood_precision (a p c₁ K R : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c₁ ≤ R ^ 2)
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ R)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    MemLp (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (32 * (1 + 1 / c₁) * Real.sqrt (a * p) *
        (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + Real.exp (-c₁ * R ^ 2 / 8))) := by
  let t := Real.sqrt a * Real.sqrt (2 * p - 1)
  let ρ := 1 / Real.sqrt (2 * p - 1)
  obtain ⟨hρ, hρp, htr, _, htR, htp⟩ := likelihood_precision_parameters a p R ha hp hsmall
  have ht : t ^ 2 ≤ c₁ / 2 := by
    have hcut' := (div_le_iff₀ hc).mp hcut
    have hlow : 1 ≤ c₁ * R ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hlow (sq_nonneg t)
    nlinarith
  have h := gaussianTiltMean_unbounded_hypercontractive t ρ p c₁ K R hp hρ hρp hc ht hR
    (by linarith) hcut β hβ U hU hcenter hexp hK
  rw [htr, Real.sq_sqrt ha.le] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  let F := Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))
  let T := Real.exp (-c₁ * R ^ 2 / 8)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.exp_nonneg _
  have hcInv : 0 ≤ 1 / c₁ := by positivity
  have hsum : 2 * F + (4 / c₁) * T ≤ 4 * (1 + 1 / c₁) * (F + T) := by
    rw [show 4 / c₁ = 4 * (1 / c₁) by ring]
    nlinarith [mul_nonneg hcInv hF]
  calc
    _ ≤ 4 * ((2 * Real.sqrt (a * p)) * (2 * F + (4 / c₁) * T)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right htp (by positivity)
    _ ≤ 4 * ((2 * Real.sqrt (a * p)) * (4 * (1 + 1 / c₁) * (F + T))) := by
      gcongr
    _ = _ := by ring

end SqrtDiffusion.Posterior
