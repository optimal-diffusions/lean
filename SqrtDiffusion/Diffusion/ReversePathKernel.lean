import SqrtDiffusion.Diffusion.ReverseSolutionPath
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Constructed full-path and returned-endpoint probability kernels -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

def reversePathKernel : Kernel (EuclideanSpace ℝ ι) (VectorPath a b ι) :=
  (Kernel.prod Kernel.id (Kernel.const _ (vectorPathLaw hab ι))).map
    (reverseSolutionPath prior hD hm heta hab)

instance reversePathKernel_isMarkov : IsMarkovKernel (reversePathKernel prior hD hm heta hab) :=
  Kernel.IsMarkovKernel.map _ (measurable_reverseSolutionPath prior hD hm heta hab)

theorem reversePathKernel_apply (x : EuclideanSpace ℝ ι) :
    reversePathKernel prior hD hm heta hab x =
      (vectorPathLaw hab ι).map (fun w => reverseSolutionPath prior hD hm heta hab (x,w)) := by
  rw [reversePathKernel,Kernel.map_apply _ (measurable_reverseSolutionPath prior hD hm heta hab),
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (measurable_reverseSolutionPath prior hD hm heta hab) measurable_prodMk_left]
  rfl

def reverseTransitionKernel : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (reversePathKernel prior hD hm heta hab).map (fun z => z ⟨b,hab,le_rfl⟩)

instance reverseTransitionKernel_isMarkov :
    IsMarkovKernel (reverseTransitionKernel prior hD hm heta hab) :=
  Kernel.IsMarkovKernel.map _ (ContinuousMap.measurable_eval _)

theorem reverseTransitionKernel_apply (x : EuclideanSpace ℝ ι) :
    reverseTransitionKernel prior hD hm heta hab x =
      (vectorPathLaw hab ι).map
        (fun w => reverseSolutionPath prior hD hm heta hab (x,w) ⟨b,hab,le_rfl⟩) := by
  have hx : Measurable (fun w : VectorPath a b ι => reverseSolutionPath prior hD hm heta hab (x,w)) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath prior hD hm heta hab).comp (measurable_prodMk_left (x := x))
  rw [reverseTransitionKernel,Kernel.map_apply _ (ContinuousMap.measurable_eval _),
    reversePathKernel_apply,Measure.map_map (ContinuousMap.measurable_eval _) hx]
  rfl

theorem reversePathKernel_initial (x : EuclideanSpace ℝ ι) :
    (reversePathKernel prior hD hm heta hab x).map (fun z => z ⟨a,le_rfl,hab⟩) = Measure.dirac x := by
  have hx : Measurable (fun w : VectorPath a b ι => reverseSolutionPath prior hD hm heta hab (x,w)) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath prior hD hm heta hab).comp (measurable_prodMk_left (x := x))
  rw [reversePathKernel_apply,Measure.map_map (ContinuousMap.measurable_eval _) hx]
  simpa only [Function.comp_def,reverseSolutionPath_initial,measure_univ,one_smul] using
    (Measure.map_const (μ := vectorPathLaw hab ι) x)

theorem reversePathKernel_singleton (x : EuclideanSpace ℝ ι) :
    reversePathKernel prior hD hm heta (a := a) le_rfl x =
      Measure.dirac (ContinuousMap.const _ x) := by
  rw [reversePathKernel_apply]
  simp_rw [reverseSolutionPath_singleton]
  simpa only [measure_univ,one_smul] using
    (Measure.map_const (μ := vectorPathLaw (a := a) le_rfl ι) (ContinuousMap.const (Icc a a) x))

theorem reverseTransitionKernel_singleton :
    reverseTransitionKernel prior hD hm heta (a := a) le_rfl = Kernel.id := by
  ext x A hA
  rw [reverseTransitionKernel,Kernel.map_apply _ (ContinuousMap.measurable_eval _),
    reversePathKernel_singleton,Measure.map_dirac' (ContinuousMap.measurable_eval _)]
  rfl

/-- Zero noise is the actual deterministic flow, not generally a constant path. -/
theorem reversePathKernel_zero_eta (x : EuclideanSpace ℝ ι) :
    reversePathKernel prior hD hm (eta := 0) (by norm_num) hab x =
      Measure.dirac (forcedReversePath prior hD hm (eta := 0) (by norm_num) hab (x,0)) := by
  rw [reversePathKernel_apply]
  simp_rw [reverseSolutionPath_zero_eta]
  simpa only [measure_univ,one_smul] using
    (Measure.map_const (μ := vectorPathLaw hab ι)
      (forcedReversePath prior hD hm (eta := 0) (by norm_num) hab (x,0)))

theorem reverseTransitionKernel_zero_eta (x : EuclideanSpace ℝ ι) :
    reverseTransitionKernel prior hD hm (eta := 0) (by norm_num) hab x =
      Measure.dirac (forcedReversePath prior hD hm (eta := 0) (by norm_num) hab (x,0)
        ⟨b,hab,le_rfl⟩) := by
  rw [reverseTransitionKernel,Kernel.map_apply _ (ContinuousMap.measurable_eval _),
    reversePathKernel_zero_eta,Measure.map_dirac' (ContinuousMap.measurable_eval _)]

end SqrtDiffusion.Diffusion
