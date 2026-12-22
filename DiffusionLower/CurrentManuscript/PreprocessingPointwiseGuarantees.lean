import DiffusionLower.CurrentManuscript.PreprocessingPaddedPromises

/-! Actual original-program guarantees on the literal all-positive pointwise paired class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 900000
variable {d m p N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

structure CurrentPointwiseGuarantees (d N : ℕ) (esc C : ℝ)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (risk : ℝ) (q : ℝ≥0∞) : Prop where
  offline_exact : ∀ o s,A.queryCount o s=(N:ℝ≥0∞)
  fresh_bound : ∀ I∈allTimePointwiseBothScoresClass d d 1 esc C,
    (∫⁻x,originalFreshCost A F I.positiveOracle x
      ∂(originalTrainingLaw kind 1 I.prior offline).prod fresh)≤q
  loss_bound : ∀ I∈allTimePointwiseBothScoresClass d d 1 esc C,
    (∫x,ambientConditionalLoss false A F fresh I x
      ∂originalTrainingLaw kind 1 I.prior offline)≤risk

theorem current_pointwise_reindex {e : ℕ} (h : e=d)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {esc C risk : ℝ} {q : ℝ≥0∞}
    (HG : CurrentPointwiseGuarantees d N esc C A F kind offline fresh risk q) :
    CurrentPointwiseGuarantees e N esc C (h.symm ▸ A) (h.symm ▸ F) kind offline fresh risk q := by
  subst e
  exact HG

theorem current_pointwise_padded_guarantees (hm : 0<m)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {esc K risk : ℝ} (he : 0≤esc) (hK : 0≤K) {q : ℝ≥0∞}
    (HG : CurrentPointwiseGuarantees (m+p) N esc (1+K) A F kind offline fresh risk q) :
    OriginalPaddedWitnessGuarantees m (m+p) esc (1+K)
      (CurrentPaddablePromise m (m+p) esc K) (originalPadNativePrep A) (originalPadNativeFresh F)
      kind ((originalPadExtraData kind p N).prod offline) fresh risk (N:ℝ≥0∞) q := by
  apply originalPadUnit_current_guarantees hm A F kind offline fresh he hK (N:ℝ≥0∞) q
    (allTimePointwiseBothScoresClass (m+p) ((m+p:ℕ):ℝ) 1 esc (1+K)) (Subset.refl _)
  · intro I _hI
    simp_rw [HG.offline_exact]
    simp
  · exact HG.fresh_bound
  · exact HG.loss_bound

theorem current_original_pad_exact_count (A : OriginalPrep (m+p) N Ω S)
    (hExact : ∀ o s,A.queryCount o s=(N:ℝ≥0∞)) :
    ∀ o s,(originalPadNativePrep A).queryCount o s=(N:ℝ≥0∞) := by
  classical
  intro o s
  let a : PositiveQuery (m+p) → Euc (m+p) :=
    fun q => originalPadReply m p q (o (originalPadQuery m p q))
  have h : (originalPadNativePrep A).queryCount o s=A.queryCount a (originalPadPrepObserve s) := by
    change (A.simulate (fun q => originalPadReply m p q.1 q.2) (originalPadQuery m p)
      (originalPadQuery_measurable m p) (originalPadReply_measurable m p) id measurable_id).queryCount o
        (originalPadPrepObserve s)=_
    unfold Algorithm.queryCount
    apply tsum_congr
    intro i
    have hi : (A.simulate (fun q => originalPadReply m p q.1 q.2) (originalPadQuery m p)
        (originalPadQuery_measurable m p) (originalPadReply_measurable m p) id measurable_id).Active o
        (originalPadPrepObserve s) i ↔ A.Active a (originalPadPrepObserve s) i := by
      simp only [Algorithm.Active,Algorithm.stopped_simulate]
      rfl
    exact if_congr hi rfl rfl
  exact h.trans (hExact a _)

end DiffusionLower.CurrentManuscript
