import SqrtDiffusion.CurrentMatching.PreprocessingCleanLaw
import SqrtDiffusion.CurrentMatching.PreprocessingPublicRescaling

/-! Physical normalization preserves losses conditional only on clean data. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {δ esc : ℝ} {Ω Λ Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Z]

theorem unitNormalize_clean_output (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) (D : PairData d N) :
    originalDataOnlyOutputKernel (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) offline fresh
      I.positiveOracle I.measurable_positiveOracle D=
    (originalDataOnlyOutputKernel A F offline fresh (unitDilationInput hd hδ hδ1 I).positiveOracle
      (unitDilationInput hd hδ hδ1 I).measurable_positiveOracle (physicalDataset δ D)).map (nativePosition δ) := by
  let J := unitDilationInput hd hδ hδ1 I
  let g := fun w : Ω × Λ => originalDataOnlyUncollapsedOut A F J.positiveOracle (physicalDataset δ D,w)
  have hg : Measurable g := (originalDataOnlyUncollapsedOut_measurable A F J.measurable_positiveOracle).comp
    measurable_prodMk_left
  change (offline.prod fresh).map _=((offline.prod fresh).map g).map _
  rw [Measure.map_map nativePosition_measurable hg]
  congr 1
  funext w
  exact (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I D w.1 w.2).2.2.2

theorem unitNormalize_clean_loss (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) (useH : Bool) (D : PairData d N) :
    originalDataOnlyLoss useH (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) offline fresh I D=
      originalDataOnlyLoss useH A F offline fresh (unitDilationInput hd hδ hδ1 I) (physicalDataset δ D) := by
  let J := unitDilationInput hd hδ hδ1 I
  let Q := originalDataOnlyOutputKernel A F offline fresh J.positiveOracle J.measurable_positiveOracle
  let QN := originalDataOnlyOutputKernel (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F)
    offline fresh I.positiveOracle I.measurable_positiveOracle
  let _ := originalDataOnlyOutputKernel_markov A F offline fresh J.positiveOracle J.measurable_positiveOracle
  let _ := originalDataOnlyOutputKernel_markov (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F)
    offline fresh I.positiveOracle I.measurable_positiveOracle
  have hQ : QN D=(Q (physicalDataset δ D)).map (nativePosition δ) := unitNormalize_clean_output hd hδ hδ1 A F offline fresh I D
  have hAcc := physical_accuracy_eq_native_accuracy hδ I.prior (Q (physicalDataset δ D))
  let Qmap := (Q (physicalDataset δ D)).map (nativePosition δ)
  let _ : IsProbabilityMeasure Qmap := (Measure.isProbabilityMeasure_map_iff nativePosition_measurable.aemeasurable).2 inferInstance
  have hCongr (U V : Measure (Euc d)) [IsProbabilityMeasure U] [IsProbabilityMeasure V] (h : U=V) :
      (if useH then sqrt (squaredHellinger I.target U) else totalVariationDistance I.target U)=
        (if useH then sqrt (squaredHellinger I.target V) else totalVariationDistance I.target V) := by
    subst V
    rfl
  refine (hCongr (QN D) Qmap hQ).trans ?_
  cases useH
  · exact hAcc.1
  · exact hAcc.2

theorem unitNormalize_clean_loss_integral (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) (useH : Bool) :
    (∫ D, originalDataOnlyLoss useH (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) offline fresh I D
      ∂trainingLaw N I.prior)=
    ∫ D, originalDataOnlyLoss useH A F offline fresh (unitDilationInput hd hδ hδ1 I) D
      ∂trainingLaw N (unitDilationInput hd hδ hδ1 I).prior := by
  let J := unitDilationInput hd hδ hδ1 I
  have hLaw : (trainingLaw N I.prior).map (physicalDataset δ)=trainingLaw N J.prior := by
    change (Measure.pi (fun _ : Fin N => I.prior)).map (fun D i => sqrt δ • D i)=
      Measure.pi (fun _ : Fin N => I.prior.map (fun x => sqrt δ • x))
    have hscale : Measurable (fun x : Euc d => sqrt δ • x) := by fun_prop
    exact Measure.pi_map_pi (fun _ => hscale.aemeasurable)
  let Q := originalDataOnlyOutputKernel A F offline fresh J.positiveOracle J.measurable_positiveOracle
  let _ := originalDataOnlyOutputKernel_markov A F offline fresh J.positiveOracle J.measurable_positiveOracle
  have hInt : Integrable (originalDataOnlyLoss useH A F offline fresh J) (trainingLaw N J.prior) := by
    cases useH
    · exact integrable_conditional_TV_kernel (trainingLaw N J.prior) (Kernel.const _ J.target) Q
    · exact integrable_conditional_ordinary_Hellinger_kernel (trainingLaw N J.prior) (Kernel.const _ J.target) Q
  simp_rw [unitNormalize_clean_loss hd hδ hδ1 A F offline fresh I useH]
  rw [← hLaw,integral_map physicalDataset_measurable.aemeasurable (hLaw.symm ▸ hInt.aestronglyMeasurable)]

end SqrtDiffusion.CurrentMatching.Preprocessing
