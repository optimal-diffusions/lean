import SqrtDiffusion.CurrentMatching.KernelParameterLaws
import Mathlib.Probability.Kernel.Composition.CompProd

/-! Pushforward of independent exogenous data and program tape to exactly
the exogenous data together with the observed saved output. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem parameterResultKernel_markov (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) :
    IsMarkovKernel (parameterResultKernel F hF q₀ o₀ f) :=
  Kernel.IsMarkovKernel.map _ ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf)

def datasetMap (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (p : L × Tape) : L × O :=
  (p.1,(parameterizedAlgorithm F hF q₀ o₀).result f p)

theorem measurable_datasetMap (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f) :
    Measurable (datasetMap F hF q₀ o₀ f) :=
  measurable_fst.prodMk ((parameterizedAlgorithm F hF q₀ o₀).measurable_result' hf)

theorem parameter_dataset_law (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (f : Q → R) (hf : Measurable f)
    (μ : Measure L) [SFinite μ] :
    (μ.prod tapeLaw).map (datasetMap F hF q₀ o₀ f) = μ.compProd (parameterResultKernel F hF q₀ o₀ f) := by
  let := parameterResultKernel_markov F hF q₀ o₀ f hf
  ext s hs
  rw [Measure.map_apply (measurable_datasetMap F hF q₀ o₀ f hf) hs,
    Measure.prod_apply ((measurable_datasetMap F hF q₀ o₀ f hf) hs),Measure.compProd_apply hs]
  apply lintegral_congr
  intro l
  rw [parameterResultKernel_apply F hF q₀ o₀ f hf l,
    Measure.map_apply ((algorithm F hF q₀ o₀ l).measurable_result' hf) (measurable_prodMk_left hs)]
  congr 1

end SqrtDiffusion.CurrentMatching.KernelCompiler
