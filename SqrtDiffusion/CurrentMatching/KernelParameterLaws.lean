import SqrtDiffusion.CurrentMatching.KernelParameters
import SqrtDiffusion.CurrentMatching.KernelModel
import Mathlib.Probability.Kernel.Composition.Prod

/-! Joint output kernels for exogenous data, with nontermination retained as
missing mass. The unrestricted kernel is used only on a.s. halting data. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

def parameterResultKernel (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) : Kernel L O :=
  ((Kernel.id : Kernel L L) ×ₖ Kernel.const L tapeLaw).map
    ((parameterizedAlgorithm F hF q₀ o₀).result f)

theorem parameterResultKernel_apply (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) (l : L) :
    parameterResultKernel F hF q₀ o₀ f l = tapeLaw.map ((algorithm F hF q₀ o₀ l).result f) := by
  rw [parameterResultKernel,Kernel.map_apply _ ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf),
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf) measurable_prodMk_left]
  congr 1

def parameterStoppedKernel (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) : Kernel L O :=
  (((Kernel.id : Kernel L L) ×ₖ Kernel.const L tapeLaw).restrict
    ((parameterizedAlgorithm F hF q₀ o₀).measurableSet_halts' hf)).map
      ((parameterizedAlgorithm F hF q₀ o₀).result f)

theorem parameterStoppedKernel_apply (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) (l : L) :
    parameterStoppedKernel F hF q₀ o₀ f hf l = stoppedOutputMeasure F hF q₀ o₀ l f := by
  ext s hs
  rw [parameterStoppedKernel,Kernel.map_apply _ ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf),
    Kernel.restrict_apply,Measure.map_apply ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf) hs,
    Measure.restrict_apply (((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf) hs),
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left
      ((((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf) hs).inter
        ((parameterizedAlgorithm F hF q₀ o₀).measurableSet_halts' hf)),
    stoppedOutputMeasure,Measure.map_apply ((algorithm F hF q₀ o₀ l).measurable_result' hf) hs,
    Measure.restrict_apply (((algorithm F hF q₀ o₀ l).measurable_result' hf) hs)]
  congr 1

theorem measurable_parameterCount (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) :
    Measurable ((parameterizedAlgorithm F hF q₀ o₀).queryCount f) := by
  classical
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((parameterizedAlgorithm F hF q₀ o₀).measurableSet_active' hf n)
    measurable_const measurable_const

end SqrtDiffusion.CurrentMatching.KernelCompiler
