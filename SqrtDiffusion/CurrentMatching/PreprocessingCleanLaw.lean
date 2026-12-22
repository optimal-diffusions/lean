import SqrtDiffusion.CurrentMatching.PreprocessingFirstLaw

/-! Canonical clean-batch conditioning integrates the public saved-state
kernel before taking TV. The conditional law is independent of realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {T : PublicTwoStage d N}

def publicCleanKernel (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) :
    Kernel (PairData d N) (Euc d) :=
  conditionalVersion T I ∘ₖ (Kernel.id ×ₖ
    publicSavedKernel N (defaultQuery d) 0 T.offline I.positiveOracle I.measurable_positiveOracle)

instance publicCleanKernel_markov (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) : IsMarkovKernel (publicCleanKernel T I) := by
  unfold publicCleanKernel
  infer_instance

def publicCleanLoss (useH : Bool) (T : PublicTwoStage d N) {δ esc : ℝ}
    (I : Input d d δ esc) : ℝ :=
  ∫ D, if useH then Real.sqrt (squaredHellinger I.target (publicCleanKernel T I D))
    else totalVariationDistance I.target (publicCleanKernel T I D) ∂trainingLaw N I.prior

theorem saved_law_at_clean (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc)
    (data : PairData d N) :
    tapeLaw.map (fun w => (prepProgram A).result I.positiveOracle (data,w))=
      publicSavedKernel N (defaultQuery d) 0 T.offline I.positiveOracle I.measurable_positiveOracle data := by
  have h := congrArg (fun K => K data) (offline_result_kernel N (defaultQuery d) 0 T.offline
    A.offlineDraw A.offline_measurable A.offline_law I.positiveOracle I.measurable_positiveOracle)
  rw [parameterResultKernel_apply _ _ _ _ _ I.measurable_positiveOracle data] at h
  exact h

theorem publicCleanKernel_apply (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc)
    (data : PairData d N) {E : Set (Euc d)} (hE : MeasurableSet E) :
    publicCleanKernel T I data E=
      ∫⁻ w, conditionalVersion T I (observedDataset A I.positiveOracle (data,w)) E ∂tapeLaw := by
  rw [publicCleanKernel,Kernel.comp_apply' _ _ _ hE,
    Kernel.lintegral_id_prod ((conditionalVersion T I).measurable_coe hE)]
  rw [← saved_law_at_clean A I data]
  have hv : Measurable (fun z : Triples d N => conditionalVersion T I (data,z) E) :=
    ((conditionalVersion T I).measurable_coe hE).comp measurable_prodMk_left
  have hp : Measurable (fun w : Tape => (prepProgram A).result I.positiveOracle (data,w)) :=
    ((prepProgram A).measurable_result' I.measurable_positiveOracle).comp measurable_prodMk_left
  rw [lintegral_map hv hp]
  rfl

private theorem privateCleanKernel_apply (A : Realization T) {δ esc : ℝ} (I : Input d d δ esc)
    (data : PairData d N) {E : Set (Euc d)} (hE : MeasurableSet E) :
    originalDataOnlyOutputKernel (prepProgram A) (freshProgram A) tapeLaw tapeLaw
      I.positiveOracle I.measurable_positiveOracle data E=
      ∫⁻ w, ambientConditionalOutput (prepProgram A) (freshProgram A) tapeLaw I.field (data,w) E ∂tapeLaw := by
  let g := originalDataOnlyUncollapsedOut (prepProgram A) (freshProgram A) I.positiveOracle
  have hg := originalDataOnlyUncollapsedOut_measurable (prepProgram A) (freshProgram A)
    I.measurable_positiveOracle
  have hgd : Measurable (fun w : Tape × Tape => g (data,w)) := hg.comp measurable_prodMk_left
  change (tapeLaw.prod tapeLaw).map (fun w => g (data,w)) E=_
  rw [Measure.map_apply hgd hE,Measure.prod_apply (hgd hE)]
  apply lintegral_congr
  intro w
  change _=(tapeLaw.map (fun l => (freshProgram A).result I.positiveOracle
    ((data,(prepProgram A).result I.positiveOracle (data,w)),l))) E
  have hfp : Measurable (fun l : Tape => (freshProgram A).result I.positiveOracle
      ((data,(prepProgram A).result I.positiveOracle (data,w)),l)) :=
    ((freshProgram A).measurable_result' I.measurable_positiveOracle).comp measurable_prodMk_left
  rw [Measure.map_apply hfp hE]
  rfl

theorem clean_conditional_law_ae (A : Realization T) {δ esc : ℝ} (I : Input d d δ esc)
    (hTerm : publicTerminates T I) :
    (fun D => originalDataOnlyOutputKernel (prepProgram A) (freshProgram A) tapeLaw tapeLaw
      I.positiveOracle I.measurable_positiveOracle D)=ᵐ[trainingLaw N I.prior] publicCleanKernel T I := by
  have hh := fresh_conditional_law_ae A I hTerm
  change ∀ᵐ p ∂(trainingLaw N I.prior).prod tapeLaw,
    ambientConditionalOutput (prepProgram A) (freshProgram A) tapeLaw I.field p=
      conditionalVersion T I (observedDataset A I.positiveOracle p) at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with D hD
  ext E hE
  rw [privateCleanKernel_apply A I D hE,publicCleanKernel_apply A I D hE]
  exact lintegral_congr_ae (hD.mono (fun _ h => congrArg (fun P : Measure (Euc d) => P E) h))

private theorem clean_metric_congr (useH : Bool) (P Q R : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (h : Q=R) :
    (if useH then Real.sqrt (squaredHellinger P Q) else totalVariationDistance P Q)=
      (if useH then Real.sqrt (squaredHellinger P R) else totalVariationDistance P R) := by
  subst R
  rfl

theorem clean_loss_law (useH : Bool) (A : Realization T) {δ esc : ℝ}
    (I : Input d d δ esc) (hTerm : publicTerminates T I) :
    (∫ D, originalDataOnlyLoss useH (prepProgram A) (freshProgram A) tapeLaw tapeLaw I D
      ∂trainingLaw N I.prior)=publicCleanLoss useH T I := by
  let _ := originalDataOnlyOutputKernel_markov (prepProgram A) (freshProgram A)
    tapeLaw tapeLaw I.positiveOracle I.measurable_positiveOracle
  apply integral_congr_ae
  filter_upwards [clean_conditional_law_ae A I hTerm] with D hD
  exact clean_metric_congr useH I.target _ _ hD

end SqrtDiffusion.CurrentMatching.Preprocessing
