import DiffusionLower.Revision20261203.PreprocessingPhysicalBlocks
import DiffusionLower.Revision20261203.PreprocessingBridgeLaw

/-! Exact Gaussian reference for the small-smoothing sign family,
including the actual independent block laws and the posterior bridge. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r m : ℕ}

theorem standardGaussian_is_smoothed_zero (r : ℕ) :
    stdGaussian (Euc r)=smoothed (Measure.dirac 0) 1 := by
  rw [smoothed_dirac]
  simp only [Real.sqrt_one,one_smul,zero_add,Measure.map_id']

theorem standardGaussian_physical_kernel (r : ℕ) :
    stdGaussian (Euc r)=volume.withDensity (fun z => ENNReal.ofReal (gaussianKernel r 1 z)) := by
  rw [standardGaussian_is_smoothed_zero,Ambiguity.smoothed_dirac_eq_withDensity (by norm_num)]
  simp only [sub_zero]

theorem native_referenceGaussian_blocks_independent (r m : ℕ) :
    (stdGaussian (Euc (r+m))).map (physicalBlockSplit r m) =
      (stdGaussian (Euc r)).prod (stdGaussian (Euc m)) := by
  let e := (physicalBlockSplit r m).toHomeomorph.toMeasurableEquiv
  have hF : Measurable (fun z : Euc (r+m) => ENNReal.ofReal (gaussianKernel (r+m) 1 z)) := by
    unfold gaussianKernel
    fun_prop
  have hA : Measurable (fun z : Euc r => ENNReal.ofReal (gaussianKernel r 1 z)) := by
    unfold gaussianKernel
    fun_prop
  have hB : Measurable (fun z : Euc m => ENNReal.ofReal (gaussianKernel m 1 z)) := by
    unfold gaussianKernel
    fun_prop
  change (stdGaussian (Euc (r+m))).map e=_
  rw [standardGaussian_physical_kernel (r+m),
    SqrtDiffusion.Channel.map_withDensity_equiv _ e _ hF]
  have hV : (volume : Measure (Euc (r+m))).map e=volume := (physicalBlockSplit_volume r m).map_eq
  rw [hV,standardGaussian_physical_kernel r,standardGaussian_physical_kernel m,prod_withDensity hA hB]
  congr 1
  funext p
  have h := gaussianKernel_physicalBlockSplit (r:=r) (m:=m) (by norm_num : (0:ℝ)<1) (e.symm p)
  change gaussianKernel (r+m) 1 (e.symm p)=gaussianKernel r 1 (e (e.symm p)).1 *
    gaussianKernel m 1 (e (e.symm p)).2 at h
  rw [e.apply_symm_apply] at h
  change ENNReal.ofReal (gaussianKernel (r+m) 1 (e.symm p))=_
  rw [h,ENNReal.ofReal_mul (gaussianKernel_pos (by norm_num : (0:ℝ)<1) _).le]

theorem native_gaussian_reference_bridge {t : ℝ} (ht : 0 < t) (z : Euc r) :
    Dense.PhysicalChannel.posterior (stdGaussian (Euc r)) t z =
      (stdGaussian (Euc r)).map (fun g => (1/(1+t)) • z+Real.sqrt (t/(1+t)) • g) := by
  let G := stdGaussian (Euc r)
  have hP : Dense.PhysicalChannel.posterior (Measure.dirac (0 : Euc r)) (1+t) z =
      Measure.dirac 0 := by
    rw [Dense.PhysicalChannel.posterior_eq_withDensity _ (by positivity : 0<1+t),
      dirac_withDensity,smoothedDensity_dirac]
    rw [div_self (gaussianKernel_pos (by positivity : (0:ℝ)<1+t) _).ne',ENNReal.ofReal_one,one_smul]
  have hB := intermediateBridgeReplay_eq_posterior (Measure.dirac (0 : Euc r))
    (by norm_num : (0:ℝ)<1) ht z
  rw [← standardGaussian_is_smoothed_zero] at hB
  rw [← hB]
  unfold intermediateBridgeReplay
  rw [hP,Measure.dirac_prod,Measure.map_map (by unfold wrappedBridgeCenter; fun_prop)
    (measurable_prodMk_left)]
  congr 1
  funext g
  simp only [Function.comp_apply,wrappedBridgeCenter,wrappedBridgeVariance,sub_zero,zero_add,one_mul]

end
end DiffusionLower.Revision20261203
