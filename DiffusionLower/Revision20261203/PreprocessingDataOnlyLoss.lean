import DiffusionLower.Revision20261203.PreprocessingDataOnlyFlat

/-! Equality of the original data-conditioned fresh law and the
compiled first-execution law, almost surely under finite paid cost. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def originalDataOnlyOutputKernel (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f) : Kernel (PairData d N) (Euc d) := by
  let μ := offline.prod fresh
  let g := originalDataOnlyUncollapsedOut A F f
  have hg : Measurable g := originalDataOnlyUncollapsedOut_measurable A F hf
  refine ⟨fun p => μ.map (fun z => g (p,z)),?_⟩
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have he (D : PairData d N) : μ.map (fun z => g (D,z)) T=μ (Prod.mk D ⁻¹' (g ⁻¹' T)) :=
    Measure.map_apply (hg.comp measurable_prodMk_left) hT
  simp_rw [he]
  exact measurable_measure_prodMk_left (hg hT)

instance originalDataOnlyOutputKernel_markov (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f) :
    IsMarkovKernel (originalDataOnlyOutputKernel A F offline fresh f hf) := by
  refine ⟨fun D => ?_⟩
  exact (Measure.isProbabilityMeasure_map_iff
    ((originalDataOnlyUncollapsedOut_measurable A F hf).comp (measurable_prodMk_left (x:=D))).aemeasurable).2
    inferInstance

def originalDataOnlyLoss (useH : Bool) (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d δ esc) (D : PairData d N) : ℝ :=
  let hf : Measurable I.positiveOracle := I.field_ok.1.comp (measurable_subtype_coe :
    Measurable (Subtype.val : PositiveQuery d → Query d))
  let Q := originalDataOnlyOutputKernel A F offline fresh I.positiveOracle hf
  if useH then sqrt (squaredHellinger I.target (Q D)) else totalVariationDistance I.target (Q D)

theorem originalDataOnly_flat_laws (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d δ esc) (μ : Measure (PairData d N)) [IsProbabilityMeasure μ]
    (hFinite : (∫⁻ p, originalDataOnlyTotalCost A F I.positiveOracle p ∂μ.prod (offline.prod fresh))≠∞) :
    let hf : Measurable I.positiveOracle := I.field_ok.1.comp (measurable_subtype_coe :
      Measurable (Subtype.val : PositiveQuery d → Query d))
    let Q := originalDataOnlyOutputKernel A F offline fresh I.positiveOracle hf
    let T := ambientConditionalOutputKernel originalEmptyPreprocessor (originalDataOnlyFlat A F)
      (offline.prod fresh) I.field I.field_ok.1
    ∀ᵐ D ∂μ, Q D=T (D,()) := by
  intro hf Q T
  let f := I.positiveOracle
  let νfresh := offline.prod fresh
  have hTop := ae_lt_top (originalDataOnlyTotalCost_measurable A F hf) hFinite
  have hOutput : ∀ᵐ p ∂μ.prod νfresh, originalDataOnlyUncollapsedOut A F f p =
      (originalDataOnlyFlat A F).result f ((p.1,()),p.2) := by
    filter_upwards [hTop] with p hp
    change A.queryCount f (p.1,p.2.1)+
      F.queryCount f ((p.1,A.result f (p.1,p.2.1)),p.2.2)<∞ at hp
    have hA : A.Halts f (p.1,p.2.1) := by
      by_contra h
      rw [A.queryCount_eq_top_of_not_halts h,top_add] at hp
      exact (lt_irrefl _ hp)
    have hF : F.Halts f ((p.1,A.result f (p.1,p.2.1)),p.2.2) := by
      by_contra h
      rw [F.queryCount_eq_top_of_not_halts h,add_top] at hp
      exact (lt_irrefl _ hp)
    exact ((originalDataOnlyFlat_counts_and_result A F f p.1 p.2.1 p.2.2).2 hA hF).symm
  filter_upwards [Measure.ae_ae_of_ae_prod hOutput] with D hD
  change νfresh.map (fun z => originalDataOnlyUncollapsedOut A F f (D,z))=
    νfresh.map (fun z => (originalDataOnlyFlat A F).result f ((D,()),z))
  exact Measure.map_congr hD

private theorem conditional_distance_of_equal_out {d : ℕ} (useH : Bool)
    (P Q T : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure T] (h : Q=T) :
    (if useH then sqrt (squaredHellinger P Q) else totalVariationDistance P Q)=
      (if useH then sqrt (squaredHellinger P T) else totalVariationDistance P T) := by
  subst T
  rfl

theorem originalDataOnly_flat_losses (useH : Bool) (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d δ esc) (μ : Measure (PairData d N)) [IsProbabilityMeasure μ]
    (hFinite : (∫⁻ p, originalDataOnlyTotalCost A F I.positiveOracle p ∂μ.prod (offline.prod fresh))≠∞) :
    (∫ D, originalDataOnlyLoss useH A F offline fresh I D ∂μ)=
      ∫ D, ambientConditionalLoss useH originalEmptyPreprocessor (originalDataOnlyFlat A F)
        (offline.prod fresh) I (D,()) ∂μ := by
  apply integral_congr_ae
  filter_upwards [originalDataOnly_flat_laws A F offline fresh I μ hFinite] with D hD
  let hf : Measurable I.positiveOracle := I.field_ok.1.comp (measurable_subtype_coe :
    Measurable (Subtype.val : PositiveQuery d → Query d))
  let Q := originalDataOnlyOutputKernel A F offline fresh I.positiveOracle hf
  let T := ambientConditionalOutputKernel originalEmptyPreprocessor (originalDataOnlyFlat A F)
    (offline.prod fresh) I.field I.field_ok.1
  let _ : IsMarkovKernel Q := originalDataOnlyOutputKernel_markov A F offline fresh _ _
  let _ : IsMarkovKernel T := ambientConditionalOutputKernel_markov _ _ _ _ _
  exact conditional_distance_of_equal_out useH I.target (Q D) (T (D,())) hD

end
end DiffusionLower.Revision20261203
