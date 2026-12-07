import SqrtDiffusion.Channel.PosteriorCopy
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma posteriorCopyLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    posteriorCopyLaw μ u = ((volume : Measure E).prod (μ.prod μ)).withDensity
      (fun p => ENNReal.ofReal (gaussianConstant ι *
        quadraticWeight (Real.exp u) p.1 p.2.1 * quadraticWeight (Real.exp u) p.1 p.2.2 /
          normalizer μ u p.1)) := by
  let w : E → E → ℝ≥0∞ := fun z x => ENNReal.ofReal
    (quadraticWeight (Real.exp u) z x / normalizer μ u z)
  let d : E → E × E → ℝ≥0∞ := fun z p => w z p.1 * w z p.2
  have hw : Measurable (Function.uncurry w) := by
    change Measurable (fun p : E × E => ENNReal.ofReal
      (quadraticWeight (Real.exp u) p.1 p.2 / normalizer μ u p.1))
    have hn : Measurable (normalizer μ u) := by
      convert (measurable_normalizer μ).comp (show Measurable (fun z : E => (u,z)) from by fun_prop) using 1
      rfl
    have hh : Measurable (fun p : E × E => quadraticWeight (Real.exp u) p.1 p.2) := by
      unfold quadraticWeight; fun_prop
    exact (hh.div (hn.comp measurable_fst)).ennreal_ofReal
  have hd : Measurable (Function.uncurry d) := by
    have h1 : Measurable (fun p : E × (E × E) => w p.1 p.2.1) := by
      convert hw.comp (show Measurable (fun p : E × (E × E) => (p.1,p.2.1)) from by fun_prop) using 1
      rfl
    have h2 : Measurable (fun p : E × (E × E) => w p.1 p.2.2) := by
      convert hw.comp (show Measurable (fun p : E × (E × E) => (p.1,p.2.2)) from by fun_prop) using 1
      rfl
    exact h1.mul h2
  have hk : posteriorCopyKernel μ u = (Kernel.const E (μ.prod μ)).withDensity d := by
    ext z s
    rw [posteriorCopyKernel_apply, posterior_eq_withDensity, prod_withDensity (by fun_prop) (by fun_prop)]
    rw [Kernel.withDensity_apply _ hd]
    rfl
  have : IsMarkovKernel ((Kernel.const E (μ.prod μ)).withDensity d) := by
    rw [← hk]
    infer_instance
  have hq : Measurable (fun z => ENNReal.ofReal (outputDensity μ u z)) := by
    have hq' : Measurable (fun z => outputDensity μ u z) := by
      convert (measurable_outputDensity μ).comp (show Measurable (fun z : E => (u,z)) from by fun_prop) using 1
      rfl
    exact hq'.ennreal_ofReal
  unfold posteriorCopyLaw
  rw [outputLaw_eq_withDensity, hk, Measure.withDensity_compProd_withDensity hq hd,
    Measure.compProd_const]
  congr 1
  funext p
  change ENNReal.ofReal (gaussianConstant ι * normalizer μ u p.1) *
    (ENNReal.ofReal (quadraticWeight (Real.exp u) p.1 p.2.1 / normalizer μ u p.1) *
      ENNReal.ofReal (quadraticWeight (Real.exp u) p.1 p.2.2 / normalizer μ u p.1)) = _
  rw [← ENNReal.ofReal_mul (div_nonneg (quadraticWeight_pos _ _ _).le (normalizer_pos μ u _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (gaussianConstant_pos (ι := ι)).le (normalizer_pos μ u _).le)]
  congr 1
  field_simp [(normalizer_pos μ u p.1).ne']
lemma measurable_posteriorCopyDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (fun p : E × (E × E) => ENNReal.ofReal (gaussianConstant ι *
      quadraticWeight (Real.exp u) p.1 p.2.1 * quadraticWeight (Real.exp u) p.1 p.2.2 /
        normalizer μ u p.1)) := by
  have hn : Measurable (normalizer μ u) := by
    convert (measurable_normalizer μ).comp (show Measurable (fun z : E => (u,z)) from by fun_prop) using 1
    rfl
  have hw1 : Measurable (fun p : E × (E × E) => quadraticWeight (Real.exp u) p.1 p.2.1) := by
    unfold quadraticWeight; fun_prop
  have hw2 : Measurable (fun p : E × (E × E) => quadraticWeight (Real.exp u) p.1 p.2.2) := by
    unfold quadraticWeight; fun_prop
  exact (((measurable_const.mul hw1).mul hw2).div (hn.comp measurable_fst)).ennreal_ofReal
lemma lintegral_posteriorCopy_density (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    (f : E × (E × E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂posteriorCopyLaw μ u) = ∫⁻ p, ENNReal.ofReal (gaussianConstant ι *
      quadraticWeight (Real.exp u) p.1 p.2.1 * quadraticWeight (Real.exp u) p.1 p.2.2 /
        normalizer μ u p.1) * f p ∂((volume : Measure E).prod (μ.prod μ)) := by
  rw [posteriorCopyLaw_eq_withDensity]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_posteriorCopyDensity μ u) hf
end SqrtDiffusion.Channel
