import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientPrior
import DiffusionLower.Dense.RevisedConstruction
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact sample generation from the actual dense prior using an
independent finite source seed. The sampler's training observation
depends only on the generating book, including its public background. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

variable {m M : ℕ}

inductive DenseTrainingToken (M : ℕ) where
  | background
  | word (i : Dense.WordIndex M)
deriving DecidableEq

instance (M : ℕ) : MeasurableSpace (DenseTrainingToken M) := ⊤

instance (M : ℕ) : MeasurableSingletonClass (DenseTrainingToken M) where
  measurableSet_singleton _ := trivial

abbrev denseTrainingSeed (m M : ℕ) := DenseTrainingToken M × Euc m

def denseTrainingSeedLaw (m M : ℕ) (β : ℝ) : Measure (denseTrainingSeed m M) :=
  ENNReal.ofReal (1-β) • (Cloud.Revised.reference m).map (fun y => (.background,y))+
    ∑ k : Dense.WordIndex M, ENNReal.ofReal (Dense.atomWeight M β k) • Measure.dirac (.word k,0)

def denseTrainingSample (C : Dense.Revised.Book m M) (p : denseTrainingSeed m M) : Euc m :=
  (if p.1=.background then p.2 else 0)+∑ k : Dense.WordIndex M, if p.1=.word k then (C k:Euc m) else 0

theorem denseTrainingSample_none (C : Dense.Revised.Book m M) (y : Euc m) :
    denseTrainingSample C (.background,y)=y := by
  classical
  simp [denseTrainingSample]

theorem denseTrainingSample_some (C : Dense.Revised.Book m M) (k : Dense.WordIndex M) (y : Euc m) :
    denseTrainingSample C (.word k,y)=C k := by
  classical
  simp [denseTrainingSample]

theorem denseTrainingSample_joint_measurable :
    Measurable (fun p : Dense.Revised.Book m M × denseTrainingSeed m M => denseTrainingSample p.1 p.2) := by
  classical
  have hNull : MeasurableSet {p : Dense.Revised.Book m M × denseTrainingSeed m M | p.2.1=.background} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton _)
  have hSome (k : Dense.WordIndex M) :
      MeasurableSet {p : Dense.Revised.Book m M × denseTrainingSeed m M | p.2.1=.word k} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton _)
  unfold denseTrainingSample
  refine ((measurable_snd.comp measurable_snd).ite hNull measurable_const).add
    (Finset.measurable_sum _ (fun k _ => ?_))
  have hI : Measurable (fun p : Dense.Revised.Book m M × denseTrainingSeed m M => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hC : Measurable (fun p : Dense.Revised.Book m M × denseTrainingSeed m M => (p.1 k : Euc m)) :=
    measurable_subtype_coe.comp hI
  exact hC.ite (hSome k) measurable_const

theorem denseTrainingSample_measurable (C : Dense.Revised.Book m M) :
    Measurable (denseTrainingSample C) := by
  exact denseTrainingSample_joint_measurable.comp (measurable_const.prodMk measurable_id)

theorem denseTrainingSample_law (C : Dense.Revised.Book m M) (β : ℝ) :
    (denseTrainingSeedLaw m M β).map (denseTrainingSample C)=Dense.Revised.prior C β := by
  classical
  let f := denseTrainingSample C
  have hf : Measurable f := denseTrainingSample_measurable C
  ext E hE
  rw [Measure.map_apply hf hE]
  unfold denseTrainingSeedLaw Dense.Revised.prior
  simp only [Measure.add_apply,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  have hPub : ((Cloud.Revised.reference m).map (fun y => (DenseTrainingToken.background,y))) (f⁻¹' E)=
      Cloud.Revised.reference m E := by
    rw [Measure.map_apply (by fun_prop) (hf hE)]
    congr 1
    ext y
    change denseTrainingSample C (.background,y)∈E ↔ y∈E
    rw [denseTrainingSample_none]
  rw [hPub]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Measure.dirac_apply' _ (hf hE),Measure.dirac_apply' _ hE]
  have H : (DenseTrainingToken.word k,0)∈f⁻¹' E ↔ (C k:Euc m)∈E := by
    change denseTrainingSample C (.word k,0)∈E ↔ _
    rw [denseTrainingSample_some]
  by_cases h : (C k:Euc m) ∈ E
  · simp [Set.indicator_of_mem (H.2 h),Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem (fun hg => h (H.1 hg)),Set.indicator_of_notMem h]

theorem denseTrainingSeedLaw_probability (hm : 0<m) (hM : 1≤M) (C : Dense.Revised.Book m M)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1) : IsProbabilityMeasure (denseTrainingSeedLaw m M β) := by
  rw [← Measure.isProbabilityMeasure_map_iff (denseTrainingSample_measurable C).aemeasurable,
    denseTrainingSample_law]
  exact Dense.Revised.isProbabilityMeasure_prior hm hM C hb hb'

end
end DiffusionLower.Revision20261203
