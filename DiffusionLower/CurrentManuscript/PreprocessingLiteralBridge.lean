import DiffusionLower.CurrentManuscript.PreprocessingRetainedInstance
import DiffusionLower.Revision20261203.PreprocessingPhysicalTwoPhaseAdapter
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional
import DiffusionLower.Revision20261203.PreprocessingLabeledOriginalProtocol

/-! The arbitrary-beta,K experiment uses literal positive score evaluations,
genuine clean training rows, and the original data-conditioned output law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
variable {r m M N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_dense_clean_dataset_law (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {β : ℝ} (hβ : 0≤β) (hβ1 : β≤1) :
    (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).map
      (fun latent => actualDenseDataset c (fun _ => 0) latent books) =
      trainingLaw N (ambientLabeledDensePrior c books β) := by
  have h := actualDenseDataset_law (N:=N) c books (fun _ => 0) hm hM hβ hβ1
  have hzero : smoothed (ambientLabeledDensePrior c books β) 0=ambientLabeledDensePrior c books β := by
    simpa only [labeledNormalizedTrainingTime,mul_zero,diffusionObservation] using
      labeledNormalization_eq_observation TrainingKind.clean 1 (ambientLabeledDensePrior c books β)
  simpa only [hzero,trainingLaw] using h

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem current_dense_positive_oracle (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) :
    (denseMaskedBorel Finset.univ c T β K E concreteLabeledSpatialGate
      (concreteLabeledTimeGate T) books) ∘ (Subtype.val : PositiveQuery (r+m) → Query (r+m)) =
      fun q : PositiveQuery (r+m) => fixedGateDenseRawField c books T β K E q.val.1 q.val.2 := by
  funext q
  exact native_dense_positive_query_literal_cutoffs c books T β K E q.val q.property

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem current_dense_conditional_output_literal
    (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (fresh : Measure Λ) (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) (x : PairData (r+m) N × Ω) :
    let raw := denseMaskedBorel Finset.univ c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) books
    let A' := A.readdress Subtype.val measurable_subtype_coe
    let F' := F.readdress Subtype.val measurable_subtype_coe
    fresh.map (fun l => F'.result raw ((x.1,A'.result raw x),l)) =
      ambientConditionalOutput A F fresh (fixedGateDenseRawField c books T β K E) x := by
  intro raw A' F'
  simp only [A',F',Algorithm.result_readdress]
  rw [current_dense_positive_oracle c books T β K E]
  rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem current_dense_fresh_count_literal
    (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) (x : (PairData (r+m) N × Ω) × Λ) :
    let raw := denseMaskedBorel Finset.univ c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) books
    let A' := A.readdress Subtype.val measurable_subtype_coe
    let F' := F.readdress Subtype.val measurable_subtype_coe
    F'.queryCount raw ((x.1.1,A'.result raw x.1),x.2) =
      originalFreshCost A F (fun q : PositiveQuery (r+m) =>
        fixedGateDenseRawField c books T β K E q.val.1 q.val.2) x := by
  intro raw A' F'
  simp only [A',F',Algorithm.result_readdress,Algorithm.queryCount_readdress]
  rw [current_dense_positive_oracle c books T β K E]
  rfl

end DiffusionLower.CurrentManuscript
