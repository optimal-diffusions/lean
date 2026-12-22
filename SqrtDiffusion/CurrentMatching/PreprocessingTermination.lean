import SqrtDiffusion.CurrentMatching.PreprocessingRealization

/-! Fresh termination is preserved exactly after integrating over the
actual public dataset. Exceptional datasets are handled by Fubini. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {T : PublicTwoStage d N}

def privateFreshTerminates (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc) : Prop :=
  ∀ᵐ p ∂(originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).prod tapeLaw,
    (freshProgram A).Halts I.positiveOracle (observedDataset A I.positiveOracle p.1,p.2)

theorem fresh_halts_iff_mass_one (A : Realization T) {D δ esc : ℝ}
    (I : Input d D δ esc) (data : Dataset d N) :
    freshStoppedKernel T I data univ = 1 ↔
      ∀ᵐ w ∂tapeLaw, (freshProgram A).Halts I.positiveOracle (data,w) := by
  rw [freshStoppedKernel,publicOutputKernel_apply,
    publicOutputLaw_apply T.fresh data I.positiveOracle I.measurable_positiveOracle univ MeasurableSet.univ,
    public_termination_iff T.fresh A.freshDraw A.fresh_measurable A.fresh_law (defaultQuery d) 0
      data I.positiveOracle I.measurable_positiveOracle]
  simp only [freshProgram,parameterized_halts]

theorem fresh_termination_law (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc) :
    publicTerminates T I ↔ privateFreshTerminates A I := by
  let dataset := observedDataset A I.positiveOracle
  have hd : Measurable dataset := measurable_observedDataset A I.positiveOracle I.measurable_positiveOracle
  have hset : MeasurableSet {data | freshStoppedKernel T I data univ = 1} :=
    measurableSet_eq_fun ((freshStoppedKernel T I).measurable_coe MeasurableSet.univ) measurable_const
  have hhalt : MeasurableSet {p : (PairData d N × Tape) × Tape |
      (freshProgram A).Halts I.positiveOracle (dataset p.1,p.2)} :=
    ((freshProgram A).measurableSet_halts' I.measurable_positiveOracle).preimage
      ((hd.comp measurable_fst).prodMk measurable_snd)
  unfold publicTerminates
  rw [← observedDataset_originalTrainingLaw A I,ae_map_iff hd.aemeasurable hset]
  simp_rw [fresh_halts_iff_mass_one A I]
  exact (Measure.ae_prod_iff_ae_ae hhalt).symm

theorem fresh_conditional_law_ae (A : Realization T) {D δ esc : ℝ}
    (I : Input d D δ esc) (ht : publicTerminates T I) :
    (fun p => ambientConditionalOutput (prepProgram A) (freshProgram A) tapeLaw I.field p) =ᵐ[
      originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw]
        (fun p => conditionalVersion T I (observedDataset A I.positiveOracle p)) := by
  have hset : MeasurableSet {data | freshStoppedKernel T I data univ = 1} :=
    measurableSet_eq_fun ((freshStoppedKernel T I).measurable_coe MeasurableSet.univ) measurable_const
  have hh := ht
  unfold publicTerminates at hh
  rw [← observedDataset_originalTrainingLaw A I,
    ae_map_iff (measurable_observedDataset A I.positiveOracle I.measurable_positiveOracle).aemeasurable hset] at hh
  filter_upwards [hh] with p hp
  exact freshProgram_conditional_law A I (observedDataset A I.positiveOracle p) hp

end SqrtDiffusion.CurrentMatching.Preprocessing
