import DiffusionLower.CurrentManuscript.SmoothingPointwiseShift
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional
import DiffusionLower.Revision20261203.PreprocessingExactFloorOriginalProtocol

/-! Pre-smoothing is a literal readdressing of score evaluations, with the same data and saved state. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace DiffusionLower.CurrentManuscript
open Revision20261203

def positiveOneShift {d : ℕ} (q : PositiveQuery d) : PositiveQuery d :=
  ⟨(1+q.val.1,q.val.2),by have h := q.property; linarith⟩

theorem positiveOneShift_measurable {d : ℕ} : Measurable (positiveOneShift (d:=d)) := by
  apply Measurable.subtype_mk
  exact (measurable_const.add (measurable_fst.comp measurable_subtype_coe)).prodMk
    (measurable_snd.comp measurable_subtype_coe)

variable {d N : ℕ} {Ω Λ T : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

def preSmoothedPrep (A : OriginalPrep d N Ω T) : OriginalPrep d N Ω T :=
  A.readdress positiveOneShift positiveOneShift_measurable

def preSmoothedFresh (F : OriginalFresh d N T Λ) : OriginalFresh d N T Λ :=
  F.readdress positiveOneShift positiveOneShift_measurable

theorem preSmoothed_exact_counts_output (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
    (o : PositiveQuery d → Euc d) (p : (PairData d N × Ω) × Λ) :
    (preSmoothedPrep A).result o p.1=A.result (o∘positiveOneShift) p.1 ∧
    (preSmoothedPrep A).queryCount o p.1=A.queryCount (o∘positiveOneShift) p.1 ∧
    originalFreshCost (preSmoothedPrep A) (preSmoothedFresh F) o p=originalFreshCost A F (o∘positiveOneShift) p ∧
    (preSmoothedFresh F).result o ((p.1.1,(preSmoothedPrep A).result o p.1),p.2)=
      F.result (o∘positiveOneShift) ((p.1.1,A.result (o∘positiveOneShift) p.1),p.2) := by
  simp only [preSmoothedPrep,preSmoothedFresh,Algorithm.result_readdress,Algorithm.queryCount_readdress,
    originalFreshCost,true_and]

theorem preSmoothed_conditional_output (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
    (fresh : Measure Λ) (f : Field d) (p : PairData d N × Ω) :
    ambientConditionalOutput (preSmoothedPrep A) (preSmoothedFresh F) fresh f p=
      ambientConditionalOutput A F fresh (oneShiftField f) p := by
  unfold ambientConditionalOutput
  simp only [preSmoothedPrep,preSmoothedFresh,Algorithm.result_readdress]
  rfl

theorem preSmoothed_training_law (P : Measure (Euc d)) (offline : Measure Ω) :
    originalTrainingLaw (N:=N) .clean 1 (smoothed P 1) offline=
      originalTrainingLaw (N:=N) .endpoint 1 P offline := rfl

end DiffusionLower.CurrentManuscript
