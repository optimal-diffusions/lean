import SqrtDiffusion.CurrentMatching.ExactStageOutput
import DiffusionLower.Revision20261203.PreprocessingConditionalMetricKernels

/-! The actual fresh output and its zero-query suppression are both
conditional laws at the same fixed original observed dataset. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set InnerProductSpace
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear ExactFresh
variable {n J N : ℕ} {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

def nativeKernel (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f) (fresh : Measure Λ) :
    Kernel (PairData (dim n J) N × Ω) (Euc (dim n J)) :=
  (Kernel.id ×ₖ Kernel.const _ fresh).map ((nativeFresh A F f hf).result f)

def nativeZeroKernel (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f) (fresh : Measure Λ) :
    Kernel (PairData (dim n J) N × Ω) (Euc (dim n J)) :=
  (Kernel.id ×ₖ Kernel.const _ fresh).map (suppress (nativeFresh A F f hf) 0)

instance nativeKernel_markov (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] : IsMarkovKernel (nativeKernel A F f hf fresh) :=
  Kernel.IsMarkovKernel.map _ ((nativeFresh A F f hf).measurable_result' hf)

instance nativeZeroKernel_markov (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] : IsMarkovKernel (nativeZeroKernel A F f hf fresh) :=
  Kernel.IsMarkovKernel.map _ (measurable_suppress (nativeFresh A F f hf) 0)

theorem nativeZeroKernel_apply (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : PairData (dim n J) N × Ω) :
    nativeZeroKernel A F f hf fresh s = fresh.map (fun w => suppress (nativeFresh A F f hf) 0 (s,w)) := by
  have hg := measurable_suppress (nativeFresh A F f hf) 0
  rw [nativeZeroKernel,Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hg measurable_prodMk_left]
  rfl

theorem measurable_scalarOracle_field {M k : ℕ} {Q R : Type*} [MeasurableSpace Q] [MeasurableSpace R]
    (P : ScalarOracle M Q R k) (u : Euc M) : Measurable (P.field u) := by
  have hc : Continuous (fun p : Euc M × Euc M => ⟪p.1,p.2⟫) := by fun_prop
  exact P.recover_measurable.comp (measurable_id.prodMk (Measurable.of_eval fun i =>
    hc.measurable.comp ((P.row_measurable i).prodMk measurable_const)))

end SqrtDiffusion.CurrentMatching.ExactProduct
