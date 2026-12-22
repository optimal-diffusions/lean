import SqrtDiffusion.CurrentMatching.ExactNativeKernels

/-! Quantitative suppression at the actual original conditional law,
before averaging over the realized clean data and offline seed. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactFresh
variable {n J N : ℕ} {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

theorem suppressed_conditional_TV_le (A : OriginalPrep (dim n J) N Ω T)
    (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (ν : Measure (PairData (dim n J) N × Ω)) [IsProbabilityMeasure ν]
    (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (target : Measure (Euc (dim n J))) [IsProbabilityMeasure target]
    {q : ℝ≥0∞} (hq : q≠∞) {τ : ℝ} (hτ : 0≤τ)
    (hCost : (∫⁻ p, originalFreshCost A F f p ∂ν.prod fresh) ≤ q)
    (hRisk : (∫ p, totalVariationDistance target (nativeKernel A F f hf fresh p) ∂ν) ≤ τ) :
    (∫ p, totalVariationDistance target (nativeZeroKernel A F f hf fresh p) ∂ν) ≤ τ+q.toReal := by
  have hInt := integrable_conditional_TV_kernel ν (Kernel.const _ target) (nativeKernel A F f hf fresh)
  change Integrable (fun p => totalVariationDistance target (nativeKernel A F f hf fresh p)) ν at hInt
  have hRiskENN : (∫⁻ p, ENNReal.ofReal (totalVariationDistance target (nativeKernel A F f hf fresh p)) ∂ν) ≤
      ENNReal.ofReal τ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => totalVariationDistance_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal hRisk
  have hCost' : (∫⁻ p, (nativeFresh A F f hf).queryCount f p ∂ν.prod fresh) ≤ q := by
    simpa only [nativeFresh_count] using hCost
  have hZero := conditional_TV_debit ν fresh target (nativeFresh A F f hf) 0 f hf hCost' hRiskENN
  change (∫⁻ p, ENNReal.ofReal (totalVariationDistance target (nativeZeroKernel A F f hf fresh p)) ∂ν) ≤
    ENNReal.ofReal τ+q at hZero
  have hZeroInt := integrable_conditional_TV_kernel ν (Kernel.const _ target) (nativeZeroKernel A F f hf fresh)
  change Integrable (fun p => totalVariationDistance target (nativeZeroKernel A F f hf fresh p)) ν at hZeroInt
  rw [← ofReal_integral_eq_lintegral_ofReal hZeroInt
    (Filter.Eventually.of_forall fun _ => totalVariationDistance_nonneg _ _)] at hZero
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hq⟩) hZero
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hq,ENNReal.toReal_ofReal hτ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => totalVariationDistance_nonneg _ _)] at hr
  exact hr

end SqrtDiffusion.CurrentMatching.ExactProduct
