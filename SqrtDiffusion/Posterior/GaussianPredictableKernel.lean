import SqrtDiffusion.Posterior.GaussianKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! # A random-parameter Gaussian likelihood kernel with an integrable multiplier

The parameter is arbitrary and measurable. Gaussian normalization supplies
true product integrability without a parameter envelope or a boundedness premise.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
open MeasureTheory ProbabilityTheory
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- Positivity and exact Gaussian normalization establish the genuine L1 product bound. -/
theorem integrable_weighted_gaussianExponential_product (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hU : Measurable U) (hw : Measurable w) (hi : Integrable w μ) :
    Integrable (fun p : Ω × E => w p.1*gaussianExponential t p.2 (U p.1)) (μ.prod (stdGaussian E)) := by
  have hm : Measurable (fun p : Ω × E => w p.1*gaussianExponential t p.2 (U p.1)) := by
    unfold gaussianExponential
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun ω => (integrable_gaussianExponential t (U ω)).const_mul (w ω)),?_⟩
  have he : (fun ω => ∫ g,‖w ω*gaussianExponential t g (U ω)‖ ∂stdGaussian E)=fun ω => |w ω| := by
    funext ω
    have hn (g : E) : ‖w ω*gaussianExponential t g (U ω)‖=|w ω| *gaussianExponential t g (U ω) := by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold gaussianExponential; positivity)]
    simp_rw [hn]
    rw [integral_const_mul,integral_gaussianExponential,mul_one]
  rw [he]
  exact hi.abs

/-- Fubini is used only after the preceding product L1 theorem. -/
theorem integral_weighted_gaussianExponential_product (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hU : Measurable U) (hw : Measurable w) (hi : Integrable w μ) :
    (∫ p : Ω × E,w p.1*gaussianExponential t p.2 (U p.1) ∂μ.prod (stdGaussian E))=∫ ω,w ω ∂μ := by
  rw [integral_prod _ (integrable_weighted_gaussianExponential_product μ t U w hU hw hi)]
  simp_rw [integral_const_mul,integral_gaussianExponential,mul_one]

end SqrtDiffusion.Posterior
