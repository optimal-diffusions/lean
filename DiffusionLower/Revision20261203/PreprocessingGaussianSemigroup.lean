import DiffusionLower.Revision20261203.PreprocessingWrappedGaussian
import DiffusionLower.Ambiguity.RevisedGaussianShiftEnergy
import DiffusionLower.Dense.PhysicalChannel

/-! The actual Gaussian semigroup density and its conditional kernel for
two successive positive times. This is a physical Gaussian identity; it
does not assume a Markovity relation about the codebook index. -/

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}

theorem bridge_kernel_product {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (x y z : Euc m) :
    gaussianKernel m T (y-z)*gaussianKernel m s (x-y) =
      gaussianKernel m (T+s) (x-z)*
      gaussianKernel m (wrappedBridgeVariance T s) (y-(z+wrappedBridgeCenter T s (x-z))) := by
  have hA : x-z-(y-z)=x-y := by abel
  have hB : y-z-wrappedBridgeCenter T s (x-z)=y-(z+wrappedBridgeCenter T s (x-z)) := by abel
  simpa only [hA,hB] using wrapped_gaussian_kernel_product hT hs (x-z) (y-z)

theorem lintegral_gaussian_kernel_eq_one {s : ℝ} (hs : 0 < s) (z : Euc m) :
    (∫⁻ y, ENNReal.ofReal (gaussianKernel m s (y-z)) ∂(volume : Measure (Euc m))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Ambiguity.Revised.gaussianKernel_integrable hs z)
    (Filter.Eventually.of_forall (fun y => (gaussianKernel_pos hs (y-z)).le)),
      Ambiguity.Revised.gaussianKernel_integral hs z,ENNReal.ofReal_one]

theorem bridge_kernel_lintegral {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x z : Euc m) :
    (∫⁻ y, ENNReal.ofReal (gaussianKernel m T (y-z))*ENNReal.ofReal (gaussianKernel m s (x-y)))
      = ENNReal.ofReal (gaussianKernel m (T+s) (x-z)) := by
  let C := z+wrappedBridgeCenter T s (x-z)
  have H (y : Euc m) : ENNReal.ofReal (gaussianKernel m T (y-z))*ENNReal.ofReal (gaussianKernel m s (x-y)) =
      ENNReal.ofReal (gaussianKernel m (T+s) (x-z))*
      ENNReal.ofReal (gaussianKernel m (wrappedBridgeVariance T s) (y-C)) := by
    rw [← ENNReal.ofReal_mul (gaussianKernel_pos hT _).le,← ENNReal.ofReal_mul
      (gaussianKernel_pos (hT.trans_le (le_add_of_nonneg_right hs.le)) _).le,bridge_kernel_product hT hs]
  simp_rw [H]
  rw [lintegral_const_mul _ (by unfold gaussianKernel; fun_prop),lintegral_gaussian_kernel_eq_one
    (wrappedBridgeVariance_pos hT hs),mul_one]

theorem actual_density_after_two_smoothings (μ : Measure (Euc m)) [IsFiniteMeasure μ]
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x : Euc m) :
    smoothedDensity (smoothed μ T) s x = smoothedDensity μ (T+s) x := by
  let _ : IsFiniteMeasure (smoothed μ T) := by unfold smoothed; infer_instance
  have hP : 0 < T+s := by positivity
  have hF : Measurable (fun (p : Euc m × Euc m) =>
      ENNReal.ofReal (gaussianKernel m T (p.1-p.2))*ENNReal.ofReal (gaussianKernel m s (x-p.1))) := by
    unfold gaussianKernel
    fun_prop
  have hG : Measurable (fun y => ENNReal.ofReal (smoothedDensity μ T y)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun y : Euc m => (T,y)) by fun_prop)).ennreal_ofReal
  have H : ENNReal.ofReal (smoothedDensity (smoothed μ T) s x) =
      ENNReal.ofReal (smoothedDensity μ (T+s) x) := by
    rw [Dense.PhysicalChannel.ofReal_smoothedDensity _ hs,
      Dense.PhysicalChannel.smoothed_eq_withDensity μ hT,
      lintegral_withDensity_eq_lintegral_mul _ hG (by unfold gaussianKernel; fun_prop),
      Dense.PhysicalChannel.ofReal_smoothedDensity _ hP]
    calc
      _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (gaussianKernel m T (y-z))*
          ENNReal.ofReal (gaussianKernel m s (x-y)) ∂μ := by
        refine lintegral_congr (fun y => ?_)
        rw [Pi.mul_apply,Dense.PhysicalChannel.ofReal_smoothedDensity _ hT,mul_comm,
          ← lintegral_const_mul _ (by unfold gaussianKernel; fun_prop)]
        exact lintegral_congr (fun z => mul_comm _ _)
      _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (gaussianKernel m T (y-z))*
          ENNReal.ofReal (gaussianKernel m s (x-y)) ∂(volume : Measure (Euc m)) ∂μ :=
        lintegral_lintegral_swap hF.aemeasurable
      _ = _ := lintegral_congr (fun z => bridge_kernel_lintegral hT hs x z)
  apply_fun ENNReal.toReal at H
  have hnon (ν : Measure (Euc m)) (t : ℝ) (ht : 0 < t) :
      0 ≤ smoothedDensity ν t x := integral_nonneg (fun y => (gaussianKernel_pos ht (x-y)).le)
  simpa only [ENNReal.toReal_ofReal (hnon _ _ hs),ENNReal.toReal_ofReal (hnon _ _ hP)] using H

end
end DiffusionLower.Revision20261203
