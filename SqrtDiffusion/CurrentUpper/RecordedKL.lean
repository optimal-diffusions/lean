import SqrtDiffusion.Algorithm.V3KLAuxChain
import SqrtDiffusion.Probability.AdaptiveHellingerSharedRecording

/-! Extended KL chain rule for the repository's literal finite recordings.
No integrability of logarithmic likelihood ratios is assumed. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators
open SqrtDiffusion.Algorithm.V3KL.Aux
universe u
variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]

private theorem recordedLaw_succ (mu : Measure H) [IsProbabilityMeasure mu]
    (K : (n : ℕ) → Kernel (RecordedHistory H E n) E) [∀n,IsMarkovKernel (K n)] (n : ℕ) :
    finiteHistoryLaw (mu.map initialRecorded) K (n+1)=
      ((finiteHistoryLaw (mu.map initialRecorded) K n) ⊗ₘ K n).map (recordedAppend n):=by
  have he:=congrArg (fun nu : Measure (RecordedHistory H E n×E) => nu.map (recordedAppend n))
    (finiteHistoryLaw_recorded_next mu K n)
  rw [Measure.map_map (recordedAppend n).measurable (recordedAppend n).symm.measurable] at he
  have hc : (recordedAppend (H:=H) (E:=E) n) ∘ (recordedAppend n).symm=id:=
    (recordedAppend n).self_comp_symm
  rwa [hc,Measure.map_id] at he

theorem klDiv_recordedLaw_le [MeasurableSpace.CountablyGenerated E]
    (mu : Measure H) [IsProbabilityMeasure mu]
    (K L : (n : ℕ) → Kernel (RecordedHistory H E n) E)
    [∀n,IsMarkovKernel (K n)] [∀n,IsMarkovKernel (L n)]
    (cost : (n : ℕ) → RecordedHistory H E n → ℝ≥0∞) (hc : ∀n,Measurable (cost n))
    (hK : ∀n,∀h,klDiv (K n h) (L n h)≤cost n h) (n : ℕ) :
    klDiv (finiteHistoryLaw (mu.map initialRecorded) K n) (finiteHistoryLaw (mu.map initialRecorded) L n)≤
      ∑i∈Finset.range n,∫⁻h,cost i h ∂finiteHistoryLaw (mu.map initialRecorded) K i:=by
  induction n with
  | zero => simp only [finiteHistoryLaw_zero,klDiv_self,Finset.range_zero,Finset.sum_empty,le_refl]
  | succ n ih =>
    rw [recordedLaw_succ mu K n,recordedLaw_succ mu L n]
    have H:=klDiv_map_le
      ((finiteHistoryLaw (mu.map initialRecorded) K n) ⊗ₘ K n)
      ((finiteHistoryLaw (mu.map initialRecorded) L n) ⊗ₘ L n) (recordedAppend n).measurable
    have Hlocal:=klDiv_compProd_le_lintegral (finiteHistoryLaw (mu.map initialRecorded) K n)
      (K n) (L n) (cost n) (hc n) (.of_forall (hK n))
    rw [klDiv_compProd_eq_add] at H
    calc
      _≤klDiv (finiteHistoryLaw (mu.map initialRecorded) K n) (finiteHistoryLaw (mu.map initialRecorded) L n)+
          ∫⁻h,cost n h ∂finiteHistoryLaw (mu.map initialRecorded) K n:=
        H.trans (add_le_add le_rfl Hlocal)
      _≤(∑i∈Finset.range n,∫⁻h,cost i h ∂finiteHistoryLaw (mu.map initialRecorded) K i)+
          ∫⁻h,cost n h ∂finiteHistoryLaw (mu.map initialRecorded) K n:=add_le_add ih le_rfl
      _=_:=(Finset.sum_range_succ _ _).symm

end SqrtDiffusion.CurrentUpper
