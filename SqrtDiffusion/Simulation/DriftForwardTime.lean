import SqrtDiffusion.Simulation.DriftForwardGaussian

/-! # Genuine integrability of the forward heat time singularity

The actual n=1 simplex normalization supplies the endpoint-singular integral;
no improper integral is replaced by a totalized zero.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set
open scoped ENNReal

/-- The positive-gap kernel weight, zero at and outside its two time endpoints. -/
def forwardHeatTimeWeight (t u : ℝ) : ℝ :=
  (Ioo (0:ℝ) t).indicator (fun u => (Real.sqrt (2*(t-u)))⁻¹) u

theorem forwardHeatTimeWeight_nonneg (t u : ℝ) : 0 ≤ forwardHeatTimeWeight t u := by
  exact indicator_nonneg (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) _

theorem measurable_forwardHeatTimeWeight (t : ℝ) : Measurable (forwardHeatTimeWeight t) :=
  (by fun_prop : Measurable (fun u : ℝ => (Real.sqrt (2*(t-u)))⁻¹)).indicator measurableSet_Ioo

/-- The original one-forward-gap simplex proves the real endpoint singularity finite. -/
lemma lintegral_forwardHeatTimeWeight {t : ℝ} (ht : 0 < t) :
    (∫⁻ u, ENNReal.ofReal (forwardHeatTimeWeight t u)) = ENNReal.ofReal (Real.sqrt (2*t)) := by
  have hs := lintegral_simplexWeight_succ 0 t
  rw [lintegral_simplexWeight 1 ht] at hs
  simp only [lintegral_simplexWeight_zero,one_mul,simplexNormalizer_one] at hs
  have hroot : (Real.sqrt 2)⁻¹*(2*Real.sqrt t) = Real.sqrt (2*t) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have hp : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  calc
    _ = ∫⁻ u in Ioo (0:ℝ) t, ENNReal.ofReal ((Real.sqrt (2*(t-u)))⁻¹) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ Ioo (0:ℝ) t <;> simp [forwardHeatTimeWeight,hu]
    _ = ∫⁻ u in Ioo (0:ℝ) t,
        ENNReal.ofReal (Real.sqrt 2)⁻¹*ENNReal.ofReal ((Real.sqrt (t-u))⁻¹) := by
      apply lintegral_congr
      intro u
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_inv,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    _ = ENNReal.ofReal (Real.sqrt 2)⁻¹*ENNReal.ofReal (2*Real.sqrt t) := by
      rw [lintegral_const_mul _ (by fun_prop),← hs]
    _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg 2)),hroot]

/-- Genuine Bochner integrability and the exact time constant of the original forward kernel. -/
theorem integrable_forwardHeatTimeWeight {t : ℝ} (ht : 0 < t) :
    Integrable (forwardHeatTimeWeight t) volume ∧
      (∫ u, forwardHeatTimeWeight t u) = Real.sqrt (2*t) := by
  have hi : Integrable (forwardHeatTimeWeight t) volume := by
    refine ⟨(measurable_forwardHeatTimeWeight t).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (forwardHeatTimeWeight_nonneg t))).2
    rw [lintegral_forwardHeatTimeWeight ht]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (forwardHeatTimeWeight_nonneg t)) hi.aestronglyMeasurable,
    lintegral_forwardHeatTimeWeight ht,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end SqrtDiffusion.Simulation
