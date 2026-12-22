import DiffusionLower.Revision20261203.PreprocessingGaussianSemigroup

/-! The Gaussian conditional kernel with a changed reference, exact posterior moments, and the actual likelihood-ratio update. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

variable {m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "pos" => Dense.PhysicalChannel.smoothedDensity_pos

theorem actual_gaussian_ratio_eq_posterior_mean (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] (f : Euc m → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    smoothedDensity (μ.withDensity (fun y => ENNReal.ofReal (f y))) t x /
      smoothedDensity μ t x = ∫ y, f y ∂Pst μ t x := by
  have hD : Measurable (fun y => ENNReal.ofReal
      (gaussianKernel m t (x-y)/smoothedDensity μ t x)) := by unfold gaussianKernel; fun_prop
  change ((∫ y, gaussianKernel m t (x-y) ∂μ.withDensity
    (fun y => ENNReal.ofReal (f y)))/smoothedDensity μ t x) = _
  rw [Dense.PhysicalChannel.posterior_eq_withDensity μ ht,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hD
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (hf0 y),ENNReal.toReal_ofReal
    (div_nonneg (gaussianKernel_pos ht _).le (pos μ ht x).le),smul_eq_mul,smul_eq_mul]
  ring

theorem actual_gaussian_posterior_memLp {F : Type*} [NormedAddCommGroup F]
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc m) {f : Euc m → F} (hf : MemLp f 2 μ) :
    MemLp f 2 (Pst μ t x) := by
  let D := (2*Real.pi*t)^(-(m:ℝ)/2)/smoothedDensity μ t x
  have hBound (a : Euc m) :
      gaussianKernel m t (x-a)/smoothedDensity μ t x ≤ D := by
    apply div_le_div_of_nonneg_right _ (pos μ ht x).le
    unfold gaussianKernel
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [Dense.PhysicalChannel.posterior_eq_withDensity μ ht]
  have hLe : μ.withDensity (fun y => ENNReal.ofReal
      (gaussianKernel m t (x-y)/smoothedDensity μ t x)) ≤ ENNReal.ofReal D • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall (fun y => ENNReal.ofReal_le_ofReal (hBound y))
  exact (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hLe

end
end DiffusionLower.Revision20261203
