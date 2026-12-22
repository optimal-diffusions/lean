import SqrtDiffusion.CurrentUpper.RecordedKL

/-! Exact extended-KL chain identity on full finite raw recordings.
The deterministic append is inverted measurably, so this step is equality. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators
universe u
variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]

private theorem klDiv_map_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (mu nu : Measure A) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (e : A≃ᵐB) :
    klDiv (mu.map e) (nu.map e)=klDiv mu nu:=by
  apply le_antisymm (klDiv_map_le mu nu e.measurable)
  have H:=klDiv_map_le (mu.map e) (nu.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self,Measure.map_id,Measure.map_id] at H
  exact H

theorem klDiv_recordedLaw_succ_eq [MeasurableSpace.CountablyGenerated E]
    (mu : Measure H) [IsProbabilityMeasure mu]
    (K L : (n : ℕ) → Kernel (RecordedHistory H E n) E)
    [∀n,IsMarkovKernel (K n)] [∀n,IsMarkovKernel (L n)] (n : ℕ) :
    klDiv (finiteHistoryLaw (mu.map initialRecorded) K (n+1)) (finiteHistoryLaw (mu.map initialRecorded) L (n+1))=
      klDiv (finiteHistoryLaw (mu.map initialRecorded) K n) (finiteHistoryLaw (mu.map initialRecorded) L n)+
      klDiv ((finiteHistoryLaw (mu.map initialRecorded) K n) ⊗ₘ K n)
        ((finiteHistoryLaw (mu.map initialRecorded) K n) ⊗ₘ L n):=by
  have H:=klDiv_map_equiv (finiteHistoryLaw (mu.map initialRecorded) K (n+1))
    (finiteHistoryLaw (mu.map initialRecorded) L (n+1)) (recordedAppend n).symm
  rw [finiteHistoryLaw_recorded_next,finiteHistoryLaw_recorded_next,klDiv_compProd_eq_add] at H
  exact H.symm

theorem klDiv_recordedLaw_eq_sum [MeasurableSpace.CountablyGenerated E]
    (mu : Measure H) [IsProbabilityMeasure mu]
    (K L : (n : ℕ) → Kernel (RecordedHistory H E n) E)
    [∀n,IsMarkovKernel (K n)] [∀n,IsMarkovKernel (L n)] (n : ℕ) :
    klDiv (finiteHistoryLaw (mu.map initialRecorded) K n) (finiteHistoryLaw (mu.map initialRecorded) L n)=
      ∑i∈Finset.range n,klDiv ((finiteHistoryLaw (mu.map initialRecorded) K i) ⊗ₘ K i)
        ((finiteHistoryLaw (mu.map initialRecorded) K i) ⊗ₘ L i):=by
  induction n with
  | zero => simp only [finiteHistoryLaw_zero,klDiv_self,Finset.range_zero,Finset.sum_empty]
  | succ n ih => rw [klDiv_recordedLaw_succ_eq,ih,Finset.sum_range_succ]

end SqrtDiffusion.CurrentUpper
