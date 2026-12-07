import SqrtDiffusion.Posterior.GaussianTranslationDensity
import SqrtDiffusion.Posterior.GaussianPredictableKernel

/-! # Genuine translated Gaussian bounded tests

The compensation follows from equality of measures under translation. The
random parameter needs only measurability; the earlier multiplier is L1.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A bounded test of the compensated translated Gaussian has its original expectation. -/
theorem gaussianExponential_compensated_test (u : E) (c : ℝ) (φ : E → ℝ)
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun g => gaussianExponential 1 g u * φ (c • (g-u))) (stdGaussian E) ∧
    (∫ g, gaussianExponential 1 g u * φ (c • (g-u)) ∂stdGaussian E) =
      ∫ g, φ (c • g) ∂stdGaussian E := by
  refine ⟨(integrable_gaussianExponential 1 u).mul_bdd
    ((hφ.comp (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall fun g => hC _), ?_⟩
  have hd := integral_withDensity_eq_integral_toReal_smul
    (μ := stdGaussian E) (f := fun g => ENNReal.ofReal (gaussianExponential 1 g u))
    (by unfold gaussianExponential; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun g => φ (c • (g-u)))
  simp only [ENNReal.toReal_ofReal (show 0 ≤ gaussianExponential 1 _ u by
    unfold gaussianExponential; positivity), smul_eq_mul] at hd
  have hm : Measurable (fun g : E => φ (c • (g-u))) := hφ.comp (by fun_prop)
  rw [← hd, ← map_add_stdGaussian_eq_withDensity,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  congr 1
  funext g
  simp only [add_sub_cancel_left]

variable {Ω : Type*} [MeasurableSpace Ω]
/-- Random measurable shifts and an L1 multiplier retain genuine product integrability. -/
theorem gaussianExponential_compensated_product (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → E) (w : Ω → ℝ) (hU : Measurable U) (hw : Measurable w)
    (hi : Integrable w μ) (c : ℝ) (φ : E → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun p : Ω × E => w p.1 * gaussianExponential 1 p.2 (U p.1) *
      φ (c • (p.2-U p.1))) (μ.prod (stdGaussian E)) ∧
    (∫ p : Ω × E, w p.1 * gaussianExponential 1 p.2 (U p.1) *
      φ (c • (p.2-U p.1)) ∂μ.prod (stdGaussian E)) =
      (∫ ω, w ω ∂μ) * ∫ g, φ (c • g) ∂stdGaussian E := by
  have hiK := (integrable_weighted_gaussianExponential_product μ 1 U w hU hw hi).mul_bdd
    (show AEStronglyMeasurable (fun p : Ω × E => φ (c • (p.2-U p.1)))
      (μ.prod (stdGaussian E)) from (hφ.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => hC _)
  refine ⟨hiK, ?_⟩
  rw [integral_prod _ hiK]
  simp_rw [mul_assoc, integral_const_mul,
    (gaussianExponential_compensated_test (U _) c φ hφ C hC).2]
  exact integral_mul_const _ _

end SqrtDiffusion.Posterior
