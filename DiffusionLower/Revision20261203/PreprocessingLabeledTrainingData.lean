import DiffusionLower.Revision20261203.PreprocessingLabeledTrainingSample
import DiffusionLower.Revision20261203.PreprocessingActualExposure
import DiffusionLower.Revision20261203.PreprocessingLabeledSourceLoss

/-! A true clean or noisy training row reveals one source label. The
source-law check is on the original ambient target, and the fixed
latent seed version reads no other private book. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 900000

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
variable {r m M N : ℕ}

def labeledTrainingIndexLaw (I : Type*) [Fintype I] [MeasurableSpace I] : Measure I :=
  (Fintype.card I:ℝ≥0∞)⁻¹ • Measure.count

omit [MeasurableSingletonClass I] in
theorem labeledTrainingIndexLaw_probability : IsProbabilityMeasure (labeledTrainingIndexLaw I) := by
  constructor
  unfold labeledTrainingIndexLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne')
    (ENNReal.natCast_ne_top _)

def labeledPhysicalTrainingRow (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (p : I × denseTrainingSeed m M) : Euc (r+m) :=
  (physicalBlockSplit r m).symm (c p.1,denseTrainingSample (books p.1) p.2)

omit [Nonempty I] in
theorem labeledPhysicalTrainingRow_joint_measurable (c : I → Euc r) :
    Measurable (fun p : (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M) =>
      labeledPhysicalTrainingRow c p.1 p.2) := by
  classical
  let S := (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M)
  let R := fun p : S => denseTrainingSample (p.1 p.2.1) p.2.2
  have hTag : Measurable (fun p : S => p.2.1) := measurable_fst.comp measurable_snd
  have hC : Measurable (fun p : S => c p.2.1) := (measurable_of_countable c).comp hTag
  have hR : Measurable R := by
    have H : R=fun p => ∑ i : I, if p.2.1=i then denseTrainingSample (p.1 i) p.2.2 else 0 := by
      funext p
      rw [Finset.sum_eq_single (p.2.1)]
      · simp [R]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [H]
    apply Finset.measurable_sum
    intro i _
    let F : S → Dense.Revised.Book m M × denseTrainingSeed m M := fun p => (p.1 i,p.2.2)
    have hF : Measurable F := ((measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
    have hG : Measurable (fun p : S => denseTrainingSample (p.1 i) p.2.2) :=
      denseTrainingSample_joint_measurable.comp hF
    exact hG.ite (hTag (measurableSet_singleton _)) measurable_const
  exact (physicalBlockSplit r m).symm.continuous.measurable.comp (hC.prodMk hR)

omit [Nonempty I] in
theorem labeledPhysicalTrainingRow_measurable (c : I → Euc r) (books : I → Dense.Revised.Book m M) :
    Measurable (labeledPhysicalTrainingRow c books) := by
  let F : I × denseTrainingSeed m M → (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M) :=
    fun p => (books,p)
  have hF : Measurable F := measurable_const.prodMk measurable_id
  let g := fun p : (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M) =>
    labeledPhysicalTrainingRow c p.1 p.2
  have hg : Measurable g := labeledPhysicalTrainingRow_joint_measurable c
  change Measurable (g ∘ F)
  exact hg.comp hF

theorem actual_labeled_training_row_law (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {β : ℝ} (hb : 0≤β) (hb' : β≤1) :
    ((labeledTrainingIndexLaw I).prod (denseTrainingSeedLaw m M β)).map
      (labeledPhysicalTrainingRow c books) = ambientLabeledDensePrior c books β := by
  let μ := denseTrainingSeedLaw m M β
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  let _ : IsProbabilityMeasure μ := denseTrainingSeedLaw_probability hm hM (books (Classical.choice ‹Nonempty I›)) hb hb'
  let f := labeledPhysicalTrainingRow c books
  have hf : Measurable f := labeledPhysicalTrainingRow_measurable c books
  ext E hE
  rw [Measure.map_apply hf hE,Measure.prod_apply (hf hE)]
  unfold ambientLabeledDensePrior ambientLabeledPrior labeledTrainingIndexLaw
  rw [lintegral_smul_measure,lintegral_count,tsum_fintype,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let e := physicalBlockSplit r m
  have he : MeasurableSet (e.symm ⁻¹' E) := e.symm.continuous.measurable hE
  let _ := Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb'
  rw [Measure.map_apply e.symm.continuous.measurable hE,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left he]
  rw [← denseTrainingSample_law (books i) β,Measure.map_apply (denseTrainingSample_measurable (books i))
    (measurable_prodMk_left he)]
  rfl

def labeledTrainingOutputRow (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (t : ℝ) (p : (I × denseTrainingSeed m M) × Euc (r+m)) : Euc (r+m) :=
  labeledPhysicalTrainingRow c books p.1+Real.sqrt t • p.2

theorem actual_labeled_noisy_training_row_law (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {β : ℝ} (hb : 0≤β) (hb' : β≤1) (t : ℝ) :
    (((labeledTrainingIndexLaw I).prod (denseTrainingSeedLaw m M β)).prod
      (stdGaussian (Euc (r+m)))).map (labeledTrainingOutputRow c books t) =
      smoothed (ambientLabeledDensePrior c books β) t := by
  unfold smoothed
  let G := stdGaussian (Euc (r+m))
  let S := (labeledTrainingIndexLaw I).prod (denseTrainingSeedLaw m M β)
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw I) := labeledTrainingIndexLaw_probability
  let _ := denseTrainingSeedLaw_probability hm hM (books (Classical.choice ‹Nonempty I›)) hb hb'
  let _ : IsProbabilityMeasure S := inferInstanceAs (IsProbabilityMeasure ((labeledTrainingIndexLaw I).prod (denseTrainingSeedLaw m M β)))
  let f := labeledPhysicalTrainingRow c books
  have hf : Measurable f := labeledPhysicalTrainingRow_measurable c books
  have hP := Measure.map_prod_map S G hf (measurable_id : Measurable (id : Euc (r+m) → Euc (r+m)))
  rw [Measure.map_id] at hP
  rw [← actual_labeled_training_row_law c books hm hM hb hb',hP,
    Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  rfl

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem labeledTrainingRow_one_label (c : I → Euc r) (b b' : I → Dense.Revised.Book m M)
    (t : ℝ) (p : (I × denseTrainingSeed m M) × Euc (r+m))
    (hRead : b' p.1.1=b p.1.1) :
    labeledTrainingOutputRow c b' t p=labeledTrainingOutputRow c b t p := by
  simp only [labeledTrainingOutputRow,labeledPhysicalTrainingRow,hRead]

end
end DiffusionLower.Revision20261203
