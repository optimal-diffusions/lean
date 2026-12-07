import SqrtDiffusion.Channel.GaussianIsometry
import Mathlib.MeasureTheory.Function.LpSpace.Basic
/-! A sufficient L8/L8/L4 criterion for the classical Gaussian divergence
isometry. Product-integrability obligations are proved by Holder bounds. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ F] [NormedSpace ℝ G]
lemma memLp_clm_apply {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {A : Ω → F →L[ℝ] G} {f : Ω → F} (hA : MemLp A p ν) (hf : MemLp f q ν) :
    MemLp (fun x => A x (f x)) r ν := by
  have hb : MemLp (fun x => ‖A x‖ * ‖f x‖) r ν := hA.norm.fun_mul hf.norm
  have hc : Continuous (fun p : (F →L[ℝ] G) × F => p.1 p.2) := by fun_prop
  apply hb.of_le_mul (c := 1) (hc.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hf.aestronglyMeasurable))
  filter_upwards [] with x
  simpa only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm] using (A x).le_opNorm (f x)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
lemma memLp_clm_comp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {A : Ω → G →L[ℝ] H} {B : Ω → F →L[ℝ] G}
    (hA : MemLp A p ν) (hB : MemLp B q ν) :
    MemLp (fun x => (A x).comp (B x)) r ν := by
  have hb : MemLp (fun x => ‖A x‖ * ‖B x‖) r ν := hA.norm.fun_mul hB.norm
  have hc : Continuous (fun p : (G →L[ℝ] H) × (F →L[ℝ] G) => p.1.comp p.2) := by fun_prop
  apply hb.of_le_mul (c := 1) (hc.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hB.aestronglyMeasurable))
  filter_upwards [] with x
  simpa only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm] using ContinuousLinearMap.opNorm_comp_le (A x) (B x)

lemma memLp_smulRight {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {A : Ω → F →L[ℝ] ℝ} {f : Ω → G} (hA : MemLp A p ν) (hf : MemLp f q ν) :
    MemLp (fun x => (A x).smulRight (f x)) r ν := by
  have hb : MemLp (fun x => ‖A x‖ * ‖f x‖) r ν := hA.norm.fun_mul hf.norm
  have hc : Continuous (fun p : (F →L[ℝ] ℝ) × G => p.1.smulRight p.2) := by fun_prop
  apply hb.of_le_mul (c := 1) (hc.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hf.aestronglyMeasurable))
  filter_upwards [] with x
  simp only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm, ContinuousLinearMap.norm_smulRight_apply]
  exact le_rfl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
lemma stdGaussian_divergence_isometry_of_memLp
    {U : E → E} {DU : E → E →L[ℝ] E} {H : E → E →L[ℝ] E →L[ℝ] E}
    (hU : ∀ z, HasFDerivAt U (DU z) z) (hDU : ∀ z, HasFDerivAt DU (H z) z)
    (hU8 : MemLp U 8 (stdGaussian E)) (hDU8 : MemLp DU 8 (stdGaussian E))
    (hH4 : MemLp H 4 (stdGaussian E)) :
    (∫ z, gaussianDivergence U DU z ^ 2 ∂stdGaussian E) =
      (∫ z, ‖U z‖^2 ∂stdGaussian E) +
      ∫ z, operatorTrace ((DU z).comp (DU z)) ∂stdGaussian E := by
  let : ENNReal.HolderTriple 8 8 4 := ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  let : ENNReal.HolderTriple 4 4 2 := ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hU4 : MemLp U 4 (stdGaussian E) := hU8.mono_exponent (by norm_num)
  have hU2 : MemLp U 2 (stdGaussian E) := hU8.mono_exponent (by norm_num)
  have hDU4 : MemLp DU 4 (stdGaussian E) := hDU8.mono_exponent (by norm_num)
  have hG8 : MemLp (id : E → E) 8 (stdGaussian E) := IsGaussian.memLp_id _ _ (by norm_num)
  have hG4 : MemLp (id : E → E) 4 (stdGaussian E) := hG8.mono_exponent (by norm_num)
  have hinner : MemLp (fun z => inner ℝ z (U z)) 4 (stdGaussian E) :=
    memLp_clm_apply (hG8.continuousLinearMap_comp (innerSL ℝ)) hU8
  have htrace8 := hDU8.continuousLinearMap_comp (operatorTrace (ι := ι))
  have htrace4 : MemLp (fun z => operatorTrace (DU z)) 4 (stdGaussian E) := htrace8.mono_exponent (by norm_num)
  have hA4 : MemLp (gaussianDivergence U DU) 4 (stdGaussian E) := hinner.sub htrace4
  have hAU2 : MemLp (fun z => gaussianDivergence U DU z • U z) 2 (stdGaussian E) := hA4.smul hU4
  have hW2 : MemLp (fun z => DU z (U z)) 2 (stdGaussian E) := memLp_clm_apply hDU4 hU4
  have hHU2 : MemLp (fun z => H z (U z)) 2 (stdGaussian E) := memLp_clm_apply hH4 hU4
  have hDUDU2 : MemLp (fun z => (DU z).comp (DU z)) 2 (stdGaussian E) := memLp_clm_comp hDU4 hDU4
  have hHtrace2 := hHU2.continuousLinearMap_comp (operatorTrace (ι := ι))
  have hT2 := hDUDU2.continuousLinearMap_comp (operatorTrace (ι := ι))
  have hDA2 : MemLp (gaussianDivergenceDerivative U DU H) 2 (stdGaussian E) := by
    have h1 := hU2.continuousLinearMap_comp (innerSL ℝ)
    have h2 : MemLp (fun z => (innerSL ℝ z).comp (DU z)) 2 (stdGaussian E) :=
      memLp_clm_comp (hG4.continuousLinearMap_comp (innerSL ℝ)) hDU4
    have h3 : MemLp (fun z => operatorTrace.comp (H z)) 4 (stdGaussian E) :=
      memLp_clm_comp (memLp_const (operatorTrace (ι := ι)) : MemLp _ ∞ _) hH4
    exact (h1.add h2).sub (h3.mono_exponent (by norm_num))
  have hDAU1 : MemLp (fun z => gaussianDivergence U DU z • DU z +
      (gaussianDivergenceDerivative U DU H z).smulRight (U z)) 1 (stdGaussian E) := by
    have h1 : MemLp (fun z => gaussianDivergence U DU z • DU z) 2 (stdGaussian E) := hA4.smul hDU4
    have h2 : MemLp (fun z => (gaussianDivergenceDerivative U DU H z).smulRight (U z)) 1 (stdGaussian E) :=
      memLp_smulRight hDA2 hU2
    have hb : MemLp (fun z => ‖gaussianDivergence U DU z • DU z‖ +
        ‖(gaussianDivergenceDerivative U DU H z).smulRight (U z)‖) 1 (stdGaussian E) :=
      (h1.norm.mono_exponent (by norm_num)).add h2.norm
    apply hb.of_le_mul (c := 1) (h1.aestronglyMeasurable.add h2.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖gaussianDivergence U DU z • DU z + (gaussianDivergenceDerivative U DU H z).smulRight (U z)‖ ≤ _
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
      norm_add_le (gaussianDivergence U DU z • DU z) ((gaussianDivergenceDerivative U DU H z).smulRight (U z))
  have hDW1 : Integrable (fun z => (DU z).comp (DU z) + (H z).flip (U z)) (stdGaussian E) := by
    have he (z : E) : (H z).flip (U z) = H z (U z) := by
      apply ContinuousLinearMap.ext
      intro w
      exact second_derivative_symmetric hU (hDU z) w (U z)
    simp_rw [he]
    have h1 := hDUDU2.integrable (by norm_num)
    have h2 := hHU2.integrable (by norm_num)
    apply (h1.norm.add h2.norm).mono' (h1.aestronglyMeasurable.add h2.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖(DU z).comp (DU z) + H z (U z)‖ ≤ _
    exact norm_add_le _ _
  apply stdGaussian_divergence_isometry_of_second_derivatives hU hDU hU2 hAU2
    (hDAU1.integrable (by norm_num)) _ hW2 hDW1
    (hHtrace2.integrable (by norm_num)) (hT2.integrable (by norm_num))
  exact (hA4.fun_mul htrace4 : MemLp _ 2 _).integrable (by norm_num)
end SqrtDiffusion.Channel
