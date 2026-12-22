import SqrtDiffusion.CurrentMatching.PreprocessingCountLaw
import SqrtDiffusion.CurrentMatching.PreprocessingLossLaw

/-! Source-facing realization of the literal public two-stage model by the
actual OriginalPrep/OriginalFresh interfaces. One pair is chosen before every
unknown input and every input subclass. Only completed triples are saved. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203

structure OriginalTransport {d N : ℕ} (T : PublicTwoStage d N)
    (P : OriginalPrep d N Tape (Triples d N)) (F : OriginalFresh d N (Triples d N) Tape) : Prop where
  offline_exact : ∀ (o : PositiveQuery d → Euc d) p, P.Halts o p ∧ P.queryCount o p = (N:ENNReal)
  dataset_law : ∀ {D δ esc : ℝ} (I : Input d D δ esc),
    (originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).map (fun p => (p.1,P.result I.positiveOracle p)) =
      publicDatasetLaw T I
  fresh_termination : ∀ {D δ esc : ℝ} (I : Input d D δ esc),
    publicTerminates T I ↔ ∀ᵐ p ∂(originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).prod tapeLaw,
      F.Halts I.positiveOracle ((p.1.1,P.result I.positiveOracle p.1),p.2)
  fresh_count : ∀ {D δ esc : ℝ} (I : Input d D δ esc),
    (∫⁻ p, originalFreshCost P F I.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).prod tapeLaw) = publicFreshCount T I
  conditional_law : ∀ {D δ esc : ℝ} (I : Input d D δ esc), publicTerminates T I →
    (fun p => ambientConditionalOutput P F tapeLaw I.field p) =ᵐ[
      originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw]
        (fun p => conditionalVersion T I (p.1,P.result I.positiveOracle p))
  conditional_loss : ∀ (useH : Bool) {δ esc : ℝ} (I : Input d d δ esc), publicTerminates T I →
    (∫ p, ambientConditionalLoss useH P F tapeLaw I p
      ∂originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw) = publicConditionalLoss useH T I

theorem exists_original_transport {d N : ℕ} (T : PublicTwoStage d N) :
    ∃ P : OriginalPrep d N Tape (Triples d N), ∃ F : OriginalFresh d N (Triples d N) Tape,
      OriginalTransport T P F := by
  obtain ⟨A⟩ := exists_realization T
  refine ⟨prepProgram A,freshProgram A,?_⟩
  exact ⟨prepProgram_exact_count A,observedDataset_originalTrainingLaw A,
    fresh_termination_law A,fresh_count_law A,fresh_conditional_law_ae A,(fun useH {_δ _esc} I ht => conditional_loss_law useH A I ht)⟩

theorem OriginalTransport.fresh_count_supremum {d N : ℕ} {T : PublicTwoStage d N}
    {P : OriginalPrep d N Tape (Triples d N)} {F : OriginalFresh d N (Triples d N) Tape}
    (h : OriginalTransport T P F) {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    (⨆ I : S, ∫⁻ p, originalFreshCost P F I.val.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean δ I.val.prior tapeLaw).prod tapeLaw) = publicFreshCountOn T S := by
  unfold publicFreshCountOn
  congr 1
  funext I
  exact h.fresh_count I.val

theorem OriginalTransport.termination_on {d N : ℕ} {T : PublicTwoStage d N}
    {P : OriginalPrep d N Tape (Triples d N)} {F : OriginalFresh d N (Triples d N) Tape}
    (h : OriginalTransport T P F) {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    (∀ I : S, publicTerminates T I.val) ↔
      ∀ I : S, ∀ᵐ p ∂(originalTrainingLaw (N:=N) .clean δ I.val.prior tapeLaw).prod tapeLaw,
        F.Halts I.val.positiveOracle ((p.1.1,P.result I.val.positiveOracle p.1),p.2) := by
  apply forall_congr'
  intro I
  exact h.fresh_termination I.val

end SqrtDiffusion.CurrentMatching.Preprocessing
