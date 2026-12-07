import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Nonnegative Cauchy–Schwarz at the exact restricted joint law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {X : Type*} [MeasurableSpace X]

/-- Take square roots of the area and remainder factors before applying
Hölder. In the signed transport proof `A` is the area ratio times the
Jacobian and `B` is the exponential of the remainder. -/
theorem lintegral_sqrtFactors_le (μ : Measure X) (R : Set X)
    (A B : X → ℝ≥0∞) (C : ℝ≥0∞)
    (ha : Measurable A) (hb : Measurable B)
    (hA : (∫⁻ x in R, A x ∂μ) ≤ 1) (hB : (∫⁻ x in R, B x ∂μ) ≤ C) :
    (∫⁻ x in R, A x ^ (1/2 : ℝ) * B x ^ (1/2 : ℝ) ∂μ) ≤ C ^ (1/2 : ℝ) := by
  have htwo : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict R) htwo
    (f := fun x => A x ^ (1/2 : ℝ)) (g := fun x => B x ^ (1/2 : ℝ))
    (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (1/2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at h
  refine h.trans ?_
  calc
    _ ≤ (1 : ℝ≥0∞) ^ (1/2 : ℝ) * C ^ (1/2 : ℝ) := by
      gcongr
    _ = _ := by simp

/-- If the exact Gaussian density change gives `e^(2S) = A*e^R`, the
integrated `e^S` cost on the same retained law is at most the square
root of the integrated remainder budget. -/
theorem lintegral_exp_half_transport_le (μ : Measure X) (R : Set X)
    (A : X → ℝ≥0∞) (S v : X → ℝ) (C : ℝ≥0∞)
    (ha : Measurable A) (hv : Measurable v)
    (he : ∀ x, ENNReal.ofReal (Real.exp (2*S x)) = A x * ENNReal.ofReal (Real.exp (v x)))
    (hA : (∫⁻ x in R, A x ∂μ) ≤ 1)
    (hB : (∫⁻ x in R, ENNReal.ofReal (Real.exp (v x)) ∂μ) ≤ C) :
    (∫⁻ x in R, ENNReal.ofReal (Real.exp (S x)) ∂μ) ≤ C ^ (1/2 : ℝ) := by
  have hpoint (x : X) :
      ENNReal.ofReal (Real.exp (S x)) =
        A x ^ (1/2 : ℝ) * ENNReal.ofReal (Real.exp (v x)) ^ (1/2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← he x,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
    congr 2
    ring
  simp_rw [hpoint]
  exact lintegral_sqrtFactors_le μ R A _
    C ha (Real.continuous_exp.measurable.comp hv).ennreal_ofReal hA hB


/-- Restrict first: the exact area identity need only hold on the
measurable event where the Picard transport estimates are valid. -/
theorem lintegral_exp_half_transport_le_on (μ : Measure X) (R : Set X)
    (A : X → ℝ≥0∞) (S v : X → ℝ) (C : ℝ≥0∞)
    (hR : MeasurableSet R) (ha : Measurable A) (hv : Measurable v)
    (he : ∀ x ∈ R, ENNReal.ofReal (Real.exp (2*S x)) = A x * ENNReal.ofReal (Real.exp (v x)))
    (hA : (∫⁻ x in R, A x ∂μ) ≤ 1)
    (hB : (∫⁻ x in R, ENNReal.ofReal (Real.exp (v x)) ∂μ) ≤ C) :
    (∫⁻ x in R, ENNReal.ofReal (Real.exp (S x)) ∂μ) ≤ C ^ (1/2 : ℝ) := by
  have hEq : (fun x => ENNReal.ofReal (Real.exp (S x))) =ᵐ[μ.restrict R]
      (fun x => A x ^ (1/2 : ℝ) * ENNReal.ofReal (Real.exp (v x)) ^ (1/2 : ℝ)) := by
    change ∀ᵐ x ∂μ.restrict R, ENNReal.ofReal (Real.exp (S x)) =
      A x ^ (1/2 : ℝ) * ENNReal.ofReal (Real.exp (v x)) ^ (1/2 : ℝ)
    rw [ae_restrict_iff' hR]
    apply ae_of_all
    intro x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← he x hx,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
    congr 2
    ring
  rw [lintegral_congr_ae hEq]
  exact lintegral_sqrtFactors_le μ R A _ C ha
    (Real.continuous_exp.measurable.comp hv).ennreal_ofReal hA hB

end SqrtDiffusion.Predictor.NovemberCausal
