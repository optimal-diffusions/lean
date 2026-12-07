import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import SqrtDiffusion.Posterior.GaussianNormalization
import SqrtDiffusion.Posterior.GaussianWeightedVectorBounds

/-! # Centered unbounded Gaussian vector replicas with their precision factor -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite actual weighted radial second moment makes its squared-inner-product
replica integrable; the integral equals its exact weighted Frobenius square. -/
theorem integral_prod_weighted_inner_sq_eq_frobenius (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r) (hU : Measurable U)
    (hrpos : ∀ ω, 0 ≤ r ω) (hi : Integrable (fun ω => r ω * ‖U ω‖ ^ 2) μ) :
    Integrable (fun ω : Ω × Ω => r ω.1 * r ω.2 * ⟪U ω.1, U ω.2⟫ ^ 2) (μ.prod μ) ∧
      (∫ ω : Ω × Ω, r ω.1 * r ω.2 * ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ) =
        frobeniusSq (realWeightedSecondMoment μ r U) := by
  have hic : Integrable (fun ω : Ω × Ω => r ω.1 * r ω.2 * ⟪U ω.1, U ω.2⟫ ^ 2) (μ.prod μ) := by
    refine (hi.mul_prod hi).mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hrpos ω.1) (hrpos ω.2)) (sq_nonneg _))]
    have hs := abs_real_inner_le_norm (U ω.1) (U ω.2)
    have hsq : ⟪U ω.1, U ω.2⟫ ^ 2 ≤ ‖U ω.1‖ ^ 2 * ‖U ω.2‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self (abs_nonneg _) hs, sq_abs ⟪U ω.1, U ω.2⟫]
    nlinarith [mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (hrpos ω.1) (hrpos ω.2))]
  refine ⟨hic, ?_⟩
  rw [integral_prod _ hic]
  exact integral_real_weighted_inner_sq r U
    (integrable_coordinate_product_of_weighted_norm_sq r U hr hU
      (by simpa only [abs_of_nonneg (hrpos _)] using hi))

/-- Centering removes the constant vector replica under genuine unbounded
integrability. The amplitude squared is extracted before any tail bound. -/
theorem integral_norm_sq_gaussianVectorNumerator_le_weighted_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hiU : Integrable U μ) (hcenter : ∫ ω, U ω ∂μ = 0)
    (henv : Integrable (gaussianVectorReplicaEnvelope t (fun _ => 1) U) μ)
    (hiW : Integrable (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2) μ) :
    ∫ g, ‖gaussianVectorNumerator μ t U g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      t ^ 2 * frobeniusSq (realWeightedSecondMoment μ
        (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U) := by
  let w := fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hwi := integral_prod_weighted_inner_sq_eq_frobenius w U hw hU (fun _ => Real.exp_nonneg _) hiW
  have hC : Integrable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫) (μ.prod μ) := by
    refine (hiU.norm.mul_prod hiU.norm).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun ω => abs_real_inner_le_norm _ _
  have hzero : (∫ ω : Ω × Ω, ⟪U ω.1, U ω.2⟫ ∂μ.prod μ) = 0 := by
    rw [← norm_integral_sq_eq_integral_prod_inner U hU hiU, hcenter, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hpoint : ∀ ω : Ω × Ω,
      |⟪U ω.1, U ω.2⟫ * (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)| ≤
        t ^ 2 * (w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫ ^ 2) := by
    intro ω
    have hExp : Real.exp (t ^ 2 * |⟪U ω.1, U ω.2⟫|) ≤ w ω.1 * w ω.2 := by
      dsimp [w]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : |⟪U ω.1, U ω.2⟫| ≤ (‖U ω.1‖ ^ 2 + ‖U ω.2‖ ^ 2) / 2 := by
        nlinarith [abs_real_inner_le_norm (U ω.1) (U ω.2), sq_nonneg (‖U ω.1‖ - ‖U ω.2‖)]
      nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t)]
    rw [abs_mul]
    calc
      _ ≤ |⟪U ω.1, U ω.2⟫| * (|t ^ 2 * ⟪U ω.1, U ω.2⟫| *
          Real.exp |t ^ 2 * ⟪U ω.1, U ω.2⟫|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_abs_mul_exp_abs _) (abs_nonneg _)
      _ = t ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 * Real.exp (t ^ 2 * |⟪U ω.1, U ω.2⟫|) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        calc
          _ = t ^ 2 * |⟪U ω.1, U ω.2⟫| ^ 2 * Real.exp (t ^ 2 * |⟪U ω.1, U ω.2⟫|) := by ring
          _ = _ := by rw [sq_abs]
      _ ≤ t ^ 2 * ⟪U ω.1, U ω.2⟫ ^ 2 * (w ω.1 * w ω.2) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by ring
  have hrem : Integrable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ *
      (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)) (μ.prod μ) := by
    refine (hwi.1.const_mul (t ^ 2)).mono' (by
      have hm : Measurable (fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫ *
          (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1)) := by fun_prop
      exact hm.aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hpoint
  have heq (ω : Ω × Ω) : ⟪U ω.1, U ω.2⟫ * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) =
      ⟪U ω.1, U ω.2⟫ * (Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) - 1) + ⟪U ω.1, U ω.2⟫ := by ring
  have hrep := integral_norm_sq_weighted_gaussianVectorNumerator t U (fun _ => 1) hU measurable_const henv
  simp only [gaussianWeightedVectorNumerator, one_mul] at hrep
  unfold gaussianVectorNumerator
  rw [hrep]
  simp_rw [heq]
  rw [integral_add hrem hC, hzero, add_zero]
  calc
    _ ≤ ∫ ω : Ω × Ω, t ^ 2 * (w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫ ^ 2) ∂μ.prod μ := by
      apply integral_mono hrem (hwi.1.const_mul _)
      intro ω
      exact (le_abs_self _).trans (hpoint ω)
    _ = _ := by rw [integral_const_mul, hwi.2]

/-- The genuine Gaussian L² numerator norm retains the square root of the
precision outside the actual positive weighted second moment. -/
theorem eLpNorm_two_gaussianVectorNumerator_le_weighted_frobenius (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hiU : Integrable U μ) (hcenter : ∫ ω, U ω ∂μ = 0)
    (henv : Integrable (gaussianVectorReplicaEnvelope t (fun _ => 1) U) μ)
    (hiW : Integrable (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2) μ) :
    eLpNorm (gaussianVectorNumerator μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (|t| * Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
        (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U))) := by
  have hm : MemLp (gaussianVectorNumerator μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    have h := memLp_two_weighted_gaussianVectorNumerator t U (fun _ => 1) hU measurable_const henv
    have heq : gaussianWeightedVectorNumerator μ t (fun _ => 1) U = gaussianVectorNumerator μ t U := by
      funext g
      simp only [gaussianWeightedVectorNumerator, gaussianVectorNumerator, one_mul]
    rw [heq] at h
    exact h
  have hn : 0 ≤ frobeniusSq (realWeightedSecondMoment μ
      (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U) := by unfold frobeniusSq; positivity
  apply eLpNorm_two_le_of_integral_norm_sq_le _ hm _ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt hn]
  exact integral_norm_sq_gaussianVectorNumerator_le_weighted_frobenius t U hU hiU hcenter henv hiW

/-- Actual vector hypercontractivity for an unbounded centered signal law,
with the exact positive weighted Frobenius factor. -/
theorem gaussianVectorNumerator_unbounded_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hiU : Integrable U μ) (hcenter : ∫ ω, U ω ∂μ = 0)
    (henv : Integrable (gaussianVectorReplicaEnvelope t (fun _ => 1) U) μ)
    (hiW : Integrable (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2) μ) :
    MemLp (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (|t| * Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
        (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U))) := by
  have hc := gaussianWeightedVectorNumerator_hypercontractive t ρ p hp hρ hρp U (fun _ => 1)
    hU measurable_const henv
  have heq (s : ℝ) : gaussianWeightedVectorNumerator μ s (fun _ => 1) U = gaussianVectorNumerator μ s U := by
    funext g
    simp only [gaussianWeightedVectorNumerator, gaussianVectorNumerator, one_mul]
  simp_rw [heq] at hc
  exact ⟨hc.1, hc.2.trans
    (eLpNorm_two_gaussianVectorNumerator_le_weighted_frobenius t U hU hiU hcenter henv hiW)⟩

/-- Exponential-moment inputs discharge all unbounded replica integrability
and give a covariance-plus-tail estimate with `|t|` multiplying both terms. -/
theorem gaussianVectorNumerator_unbounded_memLp_bound (t ρ p c₁ K R : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R) (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcut : 8 * K / c₁ ≤ R ^ 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    MemLp (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianVectorNumerator μ (t * ρ) U) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (|t| * (2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c₁) * Real.exp (-c₁ * R ^ 2 / 8))) := by
  have ha : 0 < c₁ - t ^ 2 := by nlinarith
  have hiD := integrable_rpow_mul_exp_of_exponential (μ := μ) (Θ := fun ω => ‖U ω‖ ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _) (p := 1) (b := t ^ 2) (a := c₁ - t ^ 2)
    (by positivity) ha (by simpa using hexp)
  have hiDiag : Integrable (fun ω => ‖U ω‖ ^ 2 * Real.exp (t ^ 2 * ‖U ω‖ ^ 2)) μ := by
    simpa only [Real.rpow_one] using hiD
  have henv := integrable_replicaEnvelope_of_diagonal t U (fun _ => 1) hU measurable_const
    (by simpa using hiDiag)
  have hi0 : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine hiDiag.mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := Real.one_le_exp (show 0 ≤ t ^ 2 * ‖U ω‖ ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖U ω‖)]
  have hmU : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2 hi0
  have hiW := integrable_gaussianWeighted_norm_sq t c₁ hc ht U hU hexp
  have h := gaussianVectorNumerator_unbounded_hypercontractive t ρ p hp hρ hρp U hU
    (hmU.integrable (by norm_num)) hcenter henv hiW
  refine ⟨h.1, h.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (sqrt_frobeniusSq_gaussianWeightedSecondMoment_le_cutoff t c₁ K R hc ht hR hsmall hcut U hU hexp hK)
      (abs_nonneg t)

end SqrtDiffusion.Posterior
