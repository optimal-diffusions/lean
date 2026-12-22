import DiffusionLower.CurrentManuscript.SmoothingSemigroup
import DiffusionLower.Revision20261203.PreprocessingProductFamilyKernels

/-! The variance-one smoothed family remains a genuine Markov prior kernel. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace DiffusionLower.CurrentManuscript

def kernelOneSmoothing {B : Type*} [MeasurableSpace B] {d : ℕ} (prior : Kernel B (Euc d)) : Kernel B (Euc d) :=
  (prior ×ₖ Kernel.const _ (stdGaussian (Euc d))).map (fun z : Euc d × Euc d => z.1+z.2)

theorem kernelOneSmoothing_apply {B : Type*} [MeasurableSpace B] {d : ℕ}
    (prior : Kernel B (Euc d)) [IsMarkovKernel prior] (b : B) :
    kernelOneSmoothing prior b=smoothed (prior b) 1 := by
  rw [kernelOneSmoothing,Kernel.map_apply _ (by fun_prop),Kernel.prod_apply,Kernel.const_apply,smoothed]
  simp only [Real.sqrt_one,one_smul]

instance kernelOneSmoothing_markov {B : Type*} [MeasurableSpace B] {d : ℕ}
    (prior : Kernel B (Euc d)) [IsMarkovKernel prior] : IsMarkovKernel (kernelOneSmoothing prior) := by
  refine ⟨fun b => ?_⟩
  rw [kernelOneSmoothing_apply]
  exact isProbabilityMeasure_smoothed _ _

end DiffusionLower.CurrentManuscript
