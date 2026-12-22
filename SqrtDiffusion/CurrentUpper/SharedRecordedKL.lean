import SqrtDiffusion.CurrentUpper.RecordedKL

/-! Completion-only KL on the literal full recording. The conditional
costs are averaged on the exact retained selector/predictor augmentation. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators
open SqrtDiffusion.Algorithm.V3KL.Aux
universe u
variable {H A B : Type u} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated B]
variable (mu : Measure H) [IsProbabilityMeasure mu]
variable (S : (i : ℕ) → Kernel (SharedRecordingHistory H A B i) A)
variable (C D : (i : ℕ) → Kernel (SharedRecordingHistory H A B i×A) B)
variable [∀i,IsMarkovKernel (S i)] [∀i,IsMarkovKernel (C i)] [∀i,IsMarkovKernel (D i)]

def recordedConditionalCost (cost : (i : ℕ) → SharedRecordingHistory H A B i×A → ℝ≥0∞)
    (i : ℕ) (h : SharedRecordingHistory H A B i) : ℝ≥0∞:=∫⁻a,cost i (h,a) ∂S i h

theorem klDiv_sharedRecordingLaw_le
    (cost : (i : ℕ) → SharedRecordingHistory H A B i×A → ℝ≥0∞)
    (hc : ∀i,Measurable (cost i)) (hCD : ∀i,∀h,∀ᵐ a ∂S i h,klDiv (C i (h,a)) (D i (h,a))≤cost i (h,a)) (n : ℕ) :
    klDiv (sharedRecordingLaw mu S C n) (sharedRecordingLaw mu S D n)≤
      ∫⁻h,∑i : Fin n,cost i.val (recordedAugmentation i.val n i.isLt h) ∂sharedRecordingLaw mu S C n:=by
  have hm (i : ℕ) : Measurable (recordedConditionalCost S cost i):=(hc i).lintegral_kernel_prod_right'
  have hlocal (i : ℕ) (h : SharedRecordingHistory H A B i) :
      klDiv ((S i ⊗ₖ C i) h) ((S i ⊗ₖ D i) h)≤recordedConditionalCost S cost i h:=by
    have H:=klDiv_compProd_le_lintegral (S i h) ((C i).sectR h) ((D i).sectR h)
      (fun a => cost i (h,a)) ((hc i).comp measurable_prodMk_left) (hCD i h)
    simpa only [Kernel.compProd_apply_eq_compProd_sectR,Kernel.sectR_apply,recordedConditionalCost] using H
  have H:=klDiv_recordedLaw_le mu (fun i => S i ⊗ₖ C i) (fun i => S i ⊗ₖ D i)
    (recordedConditionalCost S cost) hm hlocal n
  have hterm (i : Fin n) :
      (∫⁻h,cost i.val (recordedAugmentation i.val n i.isLt h) ∂sharedRecordingLaw mu S C n)=
      ∫⁻h,recordedConditionalCost S cost i.val h ∂sharedRecordingLaw mu S C i.val:=by
    have he:=lintegral_map (μ:=sharedRecordingLaw mu S C n) (hc i.val)
      (measurable_recordedAugmentation i.val n i.isLt)
    rw [sharedRecordingLaw_map_recordedAugmentation mu S C i.val n i.isLt,
      Measure.lintegral_compProd (hc i.val)] at he
    exact he.symm
  change klDiv (sharedRecordingLaw mu S C n) (sharedRecordingLaw mu S D n)≤
    ∑i∈Finset.range n,∫⁻h,recordedConditionalCost S cost i h ∂sharedRecordingLaw mu S C i at H
  rw [←Fin.sum_univ_eq_sum_range] at H
  have hsum : (∫⁻h,∑i : Fin n,cost i.val (recordedAugmentation i.val n i.isLt h) ∂sharedRecordingLaw mu S C n)=
      ∑i : Fin n,∫⁻h,cost i.val (recordedAugmentation i.val n i.isLt h) ∂sharedRecordingLaw mu S C n:=by
    exact lintegral_finsetSum _ (fun i _ => ((hc i.val).comp (measurable_recordedAugmentation i.val n i.isLt)))
  rw [hsum]
  simp_rw [hterm]
  exact H

end SqrtDiffusion.CurrentUpper
