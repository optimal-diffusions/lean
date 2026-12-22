import SqrtDiffusion.CurrentMatching.PreprocessingFirstProgram

/-! Conditional law and termination of the literal combined execution.
Only the clean sample vector is conditioned on; both private seeds are integrated. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {Ω Λ Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Z]

private theorem fresh_after_reassociate (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (μ : Measure (PairData d N)) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (hF : ∀ᵐ p ∂(μ.prod offline).prod fresh,
      F.Halts f ((p.1.1,A.result f p.1),p.2)) :
    ∀ᵐ p ∂μ.prod (offline.prod fresh),
      F.Halts f ((p.1,A.result f (p.1,p.2.1)),p.2.2) := by
  have hM : Measurable (fun p : PairData d N × (Ω × Λ) =>
      ((p.1,A.result f (p.1,p.2.1)),p.2.2)) := by
    exact (measurable_fst.prodMk ((A.measurable_result' hf).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd)
  rw [← (measurePreserving_prodAssoc μ offline fresh).map_eq]
  exact (ae_map_iff MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((F.measurableSet_halts' hf).preimage hM)).2 hF

theorem firstProgram_halts_ae (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (μ : Measure (PairData d N)) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (hA : ∀ p, A.Halts f p)
    (hF : ∀ᵐ p ∂(μ.prod offline).prod fresh,
      F.Halts f ((p.1.1,A.result f p.1),p.2)) :
    ∀ᵐ p ∂μ.prod (offline.prod fresh), (firstProgram A F).Halts f p := by
  filter_upwards [fresh_after_reassociate A F μ offline fresh f hf hF] with p hp
  exact firstProgram_halts A F f p (hA _) hp

theorem firstProgram_conditional_law_ae (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (μ : Measure (PairData d N)) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (hA : ∀ p, A.Halts f p)
    (hF : ∀ᵐ p ∂(μ.prod offline).prod fresh,
      F.Halts f ((p.1.1,A.result f p.1),p.2)) :
    ∀ᵐ D ∂μ, (offline.prod fresh).map (fun w => (firstProgram A F).result f (D,w))=
      originalDataOnlyOutputKernel A F offline fresh f hf D := by
  have hEq : ∀ᵐ p ∂μ.prod (offline.prod fresh),
      (firstProgram A F).result f p=originalDataOnlyUncollapsedOut A F f p := by
    filter_upwards [fresh_after_reassociate A F μ offline fresh f hf hF] with p hp
    exact firstProgram_result A F f p (hA _) hp
  filter_upwards [Measure.ae_ae_of_ae_prod hEq] with D hD
  exact Measure.map_congr hD

end SqrtDiffusion.CurrentMatching.Preprocessing
