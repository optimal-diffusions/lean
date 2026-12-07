import SqrtDiffusion.Channel.GaussianAffinityLebesgue
import SqrtDiffusion.Channel.ScaledCell
import SqrtDiffusion.Channel.PosteriorCopyDensity
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma posteriorCopy_cell_pair_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hp : μ A ≠ 0) (hq : μ B ≠ 0) (a : ℝ) (ca cb : E) {r : ℝ} (hr : 0 ≤ r)
    (hba : ∀ x ∈ A, ‖x-ca‖ ≤ r) (hbb : ∀ y ∈ B, ‖y-cb‖ ≤ r)
    {x y : E} (hx : x ∈ A) (hy : y ∈ B) :
    Integrable (gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y)) ∧
      (∫ z, gaussianCopyIntegrand (quadraticNormalizer μ a) (a•x) (a•y) z) ≤
      2*Real.exp (15*(|a| * r)^2)/(Real.sqrt (μ.real A)*Real.sqrt (μ.real B)) := by
  have hn : Measurable (quadraticNormalizer μ a) := by
    convert (measurable_quadraticNormalizer μ).comp (show Measurable (fun z : E => (a,z)) from by fun_prop) using 1
    rfl
  apply gaussianCopyIntegrand_integrable_and_bound (quadraticNormalizer μ a) hn (a•x) (a•y)
    (∫ t, a•t ∂ProbabilityTheory.cond μ A) (∫ t, a•t ∂ProbabilityTheory.cond μ B)
    (ENNReal.toReal_pos hp (measure_ne_top μ A)) (ENNReal.toReal_pos hq (measure_ne_top μ B))
    (mul_nonneg (abs_nonneg a) hr)
    (norm_scaled_cell_centered_le μ A hA hp a ca hba hx)
    (norm_scaled_cell_centered_le μ B hB hq a cb hbb hy)
    (quadraticNormalizer_pos μ a)
  · intro z
    convert quadraticNormalizer_scaled_cond_lower μ A hA hp a ca z hr hba using 1
    congr 2
    ring
  · intro z
    convert quadraticNormalizer_scaled_cond_lower μ B hB hq a cb z hr hbb using 1
    congr 2
    ring
lemma measurable_gaussianCopyIntegrand (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    Measurable (fun p : E × (E × E) => gaussianCopyIntegrand (quadraticNormalizer μ a)
      (a•p.2.1) (a•p.2.2) p.1) := by
  have hn : Measurable (quadraticNormalizer μ a) := by
    convert (measurable_quadraticNormalizer μ).comp (show Measurable (fun z : E => (a,z)) from by fun_prop) using 1
    rfl
  unfold gaussianCopyIntegrand
  exact (measurable_const.mul (by fun_prop)).div (hn.comp measurable_fst)
lemma lintegral_posteriorCopy_exp_eq (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫⁻ p : E × (E × E), ENNReal.ofReal (Real.exp ((1/32:ℝ)*
      (‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+|posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|)))
      ∂posteriorCopyLaw μ u) =
    ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal
      (gaussianCopyIntegrand (normalizer μ u) (Real.exp u • x) (Real.exp u • y) z) ∂volume ∂μ ∂μ := by
  rw [lintegral_posteriorCopy_density _ _ _ (by unfold posteriorCopyNoiseInner; fun_prop)]
  have he (p : E × (E × E)) :
      ENNReal.ofReal (gaussianConstant ι * quadraticWeight (Real.exp u) p.1 p.2.1 *
        quadraticWeight (Real.exp u) p.1 p.2.2 / normalizer μ u p.1) *
      ENNReal.ofReal (Real.exp ((1/32:ℝ)*(‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+
        |posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|))) =
      ENNReal.ofReal (gaussianCopyIntegrand (normalizer μ u) (Real.exp u • p.2.1) (Real.exp u • p.2.2) p.1) := by
    rw [← ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg (mul_nonneg (gaussianConstant_pos (ι := ι)).le (quadraticWeight_pos _ _ _).le)
        (quadraticWeight_pos _ _ _).le) (normalizer_pos μ u _).le)]
    congr 1
    unfold gaussianCopyIntegrand quadraticWeight posteriorCopyNoiseInner
    simp only [sub_eq_add_neg, neg_div, Real.exp_add, Real.exp_neg]
    ring
  simp_rw [he]
  have hm := (measurable_gaussianCopyIntegrand μ (Real.exp u)).ennreal_ofReal
  unfold normalizer
  rw [lintegral_prod_symm _ hm.aemeasurable]
  exact lintegral_prod _ hm.lintegral_prod_left'.aemeasurable
end SqrtDiffusion.Channel
