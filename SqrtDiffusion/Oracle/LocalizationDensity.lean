import SqrtDiffusion.Oracle.AffineGaussianDensity
import SqrtDiffusion.Oracle.LocalizationCoupling
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Actual conditional localization-mixture density -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def localizationDensity (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) (x z : E) : ℝ :=
  MeasureTheory.integral (μ := Channel.posterior prior u x)
    (fun y : E => queryGaussianDensity a x (Real.exp u • y) z)

theorem integrable_queryGaussianDensity_posterior (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x z : E) :
    Integrable (fun y => queryGaussianDensity a x (Real.exp u • y) z) (Channel.posterior prior u x) := by
  apply (integrable_const (queryDensityNormalizer (ι := ι) a)).mono'
  · have hmeas : Measurable (fun y => queryGaussianDensity a x (Real.exp u • y) z) := by
      unfold queryGaussianDensity affineGaussianDensity
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [] with y
    rw [Real.norm_of_nonneg (queryGaussianDensity_pos a ha x _ z).le]
    exact queryGaussianDensity_le_normalizer a ha x _ z

theorem measurable_localizationDensity (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) :
    Measurable (fun p : E × E => localizationDensity prior u a p.1 p.2) := by
  let κ : Kernel (E × E) E := (Channel.posterior prior u).comap Prod.fst measurable_fst
  have hf : StronglyMeasurable (fun p : (E × E) × E =>
      queryGaussianDensity a p.1.1 (Real.exp u • p.2) p.1.2) := by
    unfold queryGaussianDensity affineGaussianDensity
    fun_prop
  exact (hf.integral_kernel_prod_right' (κ := κ)).measurable

theorem localizationDensity_pos (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x z : E) :
    0 < localizationDensity prior u a x z := by
  unfold localizationDensity
  apply (integral_pos_iff_support_of_nonneg
    (fun y => (queryGaussianDensity_pos a ha x (Real.exp u • y) z).le)
    (integrable_queryGaussianDensity_posterior prior u a ha x z)).mpr
  have hs : Function.support (fun y => queryGaussianDensity a x (Real.exp u • y) z) = Set.univ := by
    ext y
    simp only [Function.mem_support, ne_eq, (queryGaussianDensity_pos a ha x _ z).ne',
      not_false_eq_true, Set.mem_univ]
  rw [hs, measure_univ]
  exact zero_lt_one

theorem ofReal_localizationDensity (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x z : E) :
    ENNReal.ofReal (localizationDensity prior u a x z) =
      ∫⁻ y, ENNReal.ofReal (queryGaussianDensity a x (Real.exp u • y) z)
        ∂Channel.posterior prior u x :=
  ofReal_integral_eq_lintegral_ofReal (integrable_queryGaussianDensity_posterior prior u a ha x z)
    (Filter.Eventually.of_forall (fun _y => (queryGaussianDensity_pos a ha x _ z).le))

/-- The actual posterior-mixture kernel has its actual averaged Gaussian density. -/
theorem localizationKernel_eq_withDensity (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (x : E) :
    localizationKernel prior u a x =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal (localizationDensity prior u a x z)) := by
  ext B hB
  rw [localizationKernel_apply, Measure.map_apply (by unfold coupledQuery estimateQuery; fun_prop) hB,
    Measure.prod_apply (hB.preimage (by unfold coupledQuery estimateQuery; fun_prop)), withDensity_apply _ hB]
  change (∫⁻ y, (stdGaussian E) {g | estimateQuery a x (Real.exp u • y) g ∈ B}
    ∂Channel.posterior prior u x) = _
  have hinner (y : E) : (stdGaussian E) {g | estimateQuery a x (Real.exp u • y) g ∈ B} =
      ∫⁻ z in B, ENNReal.ofReal (queryGaussianDensity a x (Real.exp u • y) z) := by
    change (stdGaussian E) ((fun g => estimateQuery a x (Real.exp u • y) g) ⁻¹' B) = _
    rw [← Measure.map_apply (show Measurable (fun g => estimateQuery a x (Real.exp u • y) g) from by
      unfold estimateQuery; fun_prop) hB, query_gaussian_eq_withDensity a ha,
      withDensity_apply _ hB]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro z
    exact (ofReal_localizationDensity prior u a ha x z).symm
  · have hm : Measurable (fun p : E × E => ENNReal.ofReal (queryGaussianDensity a x (Real.exp u • p.1) p.2)) := by
      unfold queryGaussianDensity affineGaussianDensity
      fun_prop
    exact hm.aemeasurable

end SqrtDiffusion.Oracle
