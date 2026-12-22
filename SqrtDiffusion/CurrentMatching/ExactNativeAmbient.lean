import SqrtDiffusion.CurrentMatching.ExactNativeKernels

/-! Identification with the original conditional-loss interface. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203
variable {n J N : ℕ} {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

theorem nativeKernel_ambient (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] {D δ esc : ℝ} (I : Input (dim n J) D δ esc)
    (p : PairData (dim n J) N × Ω) :
    nativeKernel A F I.positiveOracle I.measurable_positiveOracle fresh p =
      ambientConditionalOutputKernel A F fresh I.field I.field_ok.measurable p := by
  have hg := (nativeFresh A F I.positiveOracle I.measurable_positiveOracle).measurable_result' I.measurable_positiveOracle
  rw [nativeKernel,Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hg measurable_prodMk_left]
  change fresh.map _ = fresh.map _
  congr 1

theorem nativeKernel_TV (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] {δ esc : ℝ} (I : Input (dim n J) (dim n J) δ esc)
    (p : PairData (dim n J) N × Ω) :
    totalVariationDistance I.target (nativeKernel A F I.positiveOracle I.measurable_positiveOracle fresh p) =
      ambientConditionalLoss false A F fresh I p := by
  simp only [ambientConditionalLoss,Bool.false_eq_true,ite_false]
  congr 1
  exact nativeKernel_ambient A F fresh I p

end SqrtDiffusion.CurrentMatching.ExactProduct
