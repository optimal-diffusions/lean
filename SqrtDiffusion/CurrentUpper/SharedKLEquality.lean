import SqrtDiffusion.CurrentUpper.RecordedKLEquality
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferKernel

/-! Exact completion-chain entropy identity on the actual finite recording,
including infinite entropies and non-absolutely-continuous endpoint rows. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation.CCDR
open scoped ENNReal BigOperators
universe u
variable {H A B : Type u} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated B]
variable (mu : Measure H) [IsProbabilityMeasure mu]
variable (S : (i : ℕ) → Kernel (SharedRecordingHistory H A B i) A)
variable (C D : (i : ℕ) → Kernel (SharedRecordingHistory H A B i×A) B)
variable [∀i,IsMarkovKernel (S i)] [∀i,IsMarkovKernel (C i)] [∀i,IsMarkovKernel (D i)]

theorem klDiv_sharedRecordingLaw_eq_expected (n : ℕ) :
    klDiv (sharedRecordingLaw mu S C n) (sharedRecordingLaw mu S D n)=
      ∫⁻h,∑i : Fin n,klDiv (C i.val (recordedAugmentation i.val n i.isLt h))
        (D i.val (recordedAugmentation i.val n i.isLt h)) ∂sharedRecordingLaw mu S C n:=by
  have hm (i : ℕ) : Measurable (fun p => klDiv (C i p) (D i p)):=fors_measurable_kl_conditional _ _
  have hterm (i : Fin n) :
      klDiv ((sharedRecordingLaw mu S C i.val) ⊗ₘ (S i.val ⊗ₖ C i.val))
        ((sharedRecordingLaw mu S C i.val) ⊗ₘ (S i.val ⊗ₖ D i.val))=
      ∫⁻h,klDiv (C i.val (recordedAugmentation i.val n i.isLt h))
        (D i.val (recordedAugmentation i.val n i.isLt h)) ∂sharedRecordingLaw mu S C n:=by
    have he:=lintegral_map (μ:=sharedRecordingLaw mu S C n) (hm i.val)
      (measurable_recordedAugmentation i.val n i.isLt)
    rw [sharedRecordingLaw_map_recordedAugmentation mu S C i.val n i.isLt,
      Measure.lintegral_compProd (hm i.val)] at he
    rw [fors_kl_compProd_eq_lintegral_kl]
    rw [←he]
    apply lintegral_congr
    intro h
    have H:=fors_kl_compProd_eq_lintegral_kl (S i.val h) ((C i.val).sectR h) ((D i.val).sectR h)
    simpa only [Kernel.compProd_apply_eq_compProd_sectR,Kernel.sectR_apply] using H
  have H:=klDiv_recordedLaw_eq_sum mu (fun i => S i ⊗ₖ C i) (fun i => S i ⊗ₖ D i) n
  change klDiv (sharedRecordingLaw mu S C n) (sharedRecordingLaw mu S D n)=
    ∑i∈Finset.range n,klDiv ((sharedRecordingLaw mu S C i) ⊗ₘ (S i ⊗ₖ C i))
      ((sharedRecordingLaw mu S C i) ⊗ₘ (S i ⊗ₖ D i)) at H
  rw [←Fin.sum_univ_eq_sum_range] at H
  rw [H]
  simp_rw [hterm]
  symm
  exact lintegral_finsetSum _ (fun i _ => (hm i.val).comp (measurable_recordedAugmentation i.val n i.isLt))

end SqrtDiffusion.CurrentUpper
