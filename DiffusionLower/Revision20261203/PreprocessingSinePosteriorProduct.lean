import DiffusionLower.Revision20261203.PreprocessingSineGaussianBridge
import DiffusionLower.Revision20261203.PreprocessingSineOrthantPrior
import DiffusionLower.Ambiguity.GaussianDecoder

/-! The actual split Gaussian posterior in the small-smoothing example.
The payload posterior sine calculation is evaluated against the original
physical noise, at the exact variance t/(1+t). -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real
open scoped ENNReal RealInnerProductSpace BigOperators NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

variable {r m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior

theorem physical_split_product_posterior (μ : Measure (Euc r)) (ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0<t)
    (y : Euc (r+m)) :
    (Pst ((μ.prod ν).map (physicalBlockSplit r m).symm) t y).map
      (physicalBlockSplit r m) =
    (Pst μ t (physicalBlockSplit r m y).1).prod (Pst ν t (physicalBlockSplit r m y).2) := by
  let e := (physicalBlockSplit r m).toHomeomorph.toMeasurableEquiv
  let V := (μ.prod ν).map e.symm
  let _ : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  let A := fun a : Euc r => ENNReal.ofReal
    (gaussianKernel r t ((e y).1-a)/smoothedDensity μ t (e y).1)
  let B := fun b : Euc m => ENNReal.ofReal
    (gaussianKernel m t ((e y).2-b)/smoothedDensity ν t (e y).2)
  let H := fun v : Euc (r+m) => ENNReal.ofReal
    (gaussianKernel (r+m) t (y-v)/smoothedDensity V t y)
  have hA : Measurable A := by unfold A gaussianKernel; fun_prop
  have hB : Measurable B := by unfold B gaussianKernel; fun_prop
  have hH : Measurable H := by unfold H gaussianKernel; fun_prop
  change (Pst V t y).map e=(Pst μ t (e y).1).prod (Pst ν t (e y).2)
  rw [Dense.PhysicalChannel.posterior_eq_withDensity V ht]
  change (V.withDensity H).map e=_
  rw [SqrtDiffusion.Channel.map_withDensity_equiv V e H hH]
  have hV : V.map e=μ.prod ν := by
    unfold V
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [e.self_comp_symm,Measure.map_id]
  rw [hV,Dense.PhysicalChannel.posterior_eq_withDensity μ ht,
    Dense.PhysicalChannel.posterior_eq_withDensity ν ht]
  change (μ.prod ν).withDensity (fun p => H (e.symm p))=
    (μ.withDensity A).prod (ν.withDensity B)
  rw [prod_withDensity hA hB]
  congr 1
  funext p
  have hG := gaussianKernel_physicalBlockSplit ht (y-e.symm p)
  change gaussianKernel (r+m) t (y-e.symm p)=
    gaussianKernel r t ((physicalBlockSplit r m (y-e.symm p)).1) *
      gaussianKernel m t ((physicalBlockSplit r m (y-e.symm p)).2) at hG
  have hLP : physicalBlockSplit r m (y-e.symm p)=e y-p := by
    rw [map_sub]
    congr 1
    exact e.apply_symm_apply p
  rw [hLP] at hG
  have hD : smoothedDensity V t y=smoothedDensity μ t (e y).1*smoothedDensity ν t (e y).2 :=
    physical_split_smoothed_refProd_density μ ν ht y
  unfold H A B
  rw [hG,hD]
  change ENNReal.ofReal (gaussianKernel r t ((e y).1-p.1)*gaussianKernel m t ((e y).2-p.2) /
    (smoothedDensity μ t (e y).1*smoothedDensity ν t (e y).2))=_
  rw [mul_div_mul_comm,ENNReal.ofReal_mul
    (div_nonneg (gaussianKernel_pos ht _).le (Dense.PhysicalChannel.smoothedDensity_pos μ ht _).le)]

theorem true_ambient_referenceGaussian_posterior_blocks (r m : ℕ)
    {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    (Pst (stdGaussian (Euc (r+m))) t y).map (physicalBlockSplit r m) =
      (Pst (stdGaussian (Euc r)) t (physicalBlockSplit r m y).1).prod
        (Pst (stdGaussian (Euc m)) t (physicalBlockSplit r m y).2) := by
  have hProd := native_referenceGaussian_blocks_independent r m
  have hV : ((stdGaussian (Euc r)).prod (stdGaussian (Euc m))).map
      (physicalBlockSplit r m).symm=stdGaussian (Euc (r+m)) := by
    rw [← hProd,Measure.map_map (physicalBlockSplit r m).symm.continuous.measurable
      (physicalBlockSplit r m).continuous.measurable]
    simp only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply]
    change Measure.map id (stdGaussian (Euc (r+m)))=_
    exact Measure.map_id
  rw [← hV]
  exact physical_split_product_posterior _ _ ht y

theorem actual_gaussian_bridge_payload_sine {m : ℕ} (i : Fin m) (a : ℝ)
    {t : ℝ} (ht : 0<t) (x : Euc m) :
    (∫ u, sin (a*u i) ∂Pst (stdGaussian (Euc m)) t x)=
      exp (-(t/(1+t))*a^2/2)*sin (a*x i/(1+t)) := by
  let s := t/(1+t)
  let a₀ := x i/(1+t)
  let q := (Real.sqrt s)^2
  have hs : 0 ≤ s := div_nonneg ht.le (by positivity)
  have hQ : q=s := Real.sq_sqrt hs
  let S := fun u : ℝ => sin (a*(a₀+sqrt s*u))
  have hS : Measurable S := by unfold S; fun_prop
  have hT : Measurable (fun g : Euc m => (1/(1+t)) • x+sqrt s • g) := by fun_prop
  have hSin : Measurable (fun u : Euc m => sin (a*u i)) := by fun_prop
  rw [native_gaussian_reference_bridge ht,integral_map hT.aemeasurable hSin.aestronglyMeasurable]
  have hpoint (g : Euc m) : sin (a*(((1/(1+t)) • x+sqrt s • g) i))=S (g i) := by
    change sin (a*((1/(1+t))*x i+sqrt s*g i))=sin (a*(x i/(1+t)+sqrt s*g i))
    ring_nf
  simp_rw [hpoint]
  rw [← integral_map (φ:=fun g : Euc m => g i) (f:=S) (by fun_prop) hS.aestronglyMeasurable,
    Ambiguity.stdGaussian_map_coordinate]
  unfold S
  have hMap : (gaussianReal 0 1).map (fun g => a₀+sqrt s*g)=
      ((gaussianReal 0 1).map (fun g => sqrt s*g)).map (fun g => a₀+g) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← integral_map (φ:=fun g : ℝ => a₀+sqrt s*g) (f:=fun g : ℝ => sin (a*g))
    (by fun_prop) (by fun_prop),hMap,gaussianReal_map_const_mul,gaussianReal_map_const_add,integral_gaussian_sine]
  simp only [mul_zero,zero_add,mul_one,NNReal.coe_mk]
  change exp (-q*a^2/2)*sin (a*a₀)=_
  rw [hQ]
  unfold a₀ s
  ring_nf

end
end DiffusionLower.Revision20261203
