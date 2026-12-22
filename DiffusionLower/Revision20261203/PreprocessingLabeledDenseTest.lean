import DiffusionLower.Revision20261203.PreprocessingLabeledActualRecognition
import DiffusionLower.Revision20261203.PreprocessingLabeledGateTail
import DiffusionLower.Dense.RevisedOracleEnergy

/-! The two sides of the actual fresh recognition test after exposing
some labels: a positive target hit on each unexposed source, but at most
one unexposed book can explain any point chosen by the reference run. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def denseUnseenTest (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (U : Finset I) : Set (Euc (r+m)) :=
  (physicalBlockSplit r m) ⁻¹'
    labeledFreshRecognition (fun j => {z | isolatedLabel c z j})
      (fun j => Cloud.Revised.rawRecognition (fun k => (books j k : Euc m))) U

theorem actual_dense_labeled_test_target_mass (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) (U : Finset I)
    (hm : 0<m) (hM : 1≤M) {a β : ℝ} (ha : 0<a) (hb : 0≤β) (hb' : β≤1)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2) :
    ((Fintype.card I:ℝ≥0∞)⁻¹ * U.card)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/32))) *
        ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*β)) ≤
      smoothed (ambientLabeledDensePrior c books β) 1 (denseUnseenTest c books U) := by
  let ν := fun i => Dense.Revised.prior (books i) β
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb'
  unfold denseUnseenTest ambientLabeledDensePrior
  apply actual_labeled_fresh_recognition_lower c ν hν _ _ U
    (measurableSet_isolatedLabel c) (fun j => Cloud.Revised.measurableSet_rawRecognition _)
      (by norm_num : (0:ℝ)<1)
  · intro j _
    let P := smoothed (Measure.dirac (c j)) 1
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_smoothed _ _
    let L := {z | isolatedLabel c z j}
    have h := true_smoothed_label_failure c j ha (by norm_num : (0:ℝ)<1) (hSep j)
    change P Lᶜ≤ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*(1:ℝ)))) at h
    rw [mul_one] at h
    change 1-ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/32))≤P L
    rw [← compl_compl L,measure_compl (measurableSet_isolatedLabel c j).compl
      (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left h _
  · intro j _
    have hdom : (∑ k : Dense.WordIndex M, ENNReal.ofReal (Dense.atomWeight M β k) •
        Measure.dirac (books j k : Euc m)) ≤ ν j := by
      unfold ν Dense.Revised.prior
      exact Measure.le_add_left le_rfl
    have h := Cloud.Revised.raw_private_mass (books j) (Dense.atomWeight M β)
      (fun k => Dense.atomWeight_nonneg hb k) (ν j) hdom
    rw [Dense.sum_atomWeight hM] at h
    exact h

omit [Fintype I] [Nonempty I] in
theorem actual_labeled_test_blind_from_single_book (c : I → Euc r) (U : Finset I)
    (μ : Measure (I → Dense.Revised.Book m M)) {b : ℝ≥0∞}
    (hB : ∀ i ∈ U, ∀ y : Euc m,
      μ {books | y∈Cloud.Revised.rawRecognition (fun k => (books i k : Euc m))}≤b)
    (y : Euc (r+m)) : μ {books | y∈denseUnseenTest c books U}≤b := by
  let p := physicalBlockSplit r m y
  let E := {books : I → Dense.Revised.Book m M | y∈denseUnseenTest c books U}
  by_cases H : ∃ i ∈ U, isolatedLabel c p.1 i
  · obtain ⟨i,hi,hiso⟩ := H
    have hSub : E ⊆ {books | p.2∈Cloud.Revised.rawRecognition (fun k => (books i k : Euc m))} := by
      intro books hE
      change p∈labeledFreshRecognition (fun j => {z | isolatedLabel c z j})
        (fun j => Cloud.Revised.rawRecognition (fun k => (books j k : Euc m))) U at hE
      unfold labeledFreshRecognition at hE
      obtain ⟨j,_,hjL,hjB⟩ := mem_iUnion₂.1 hE
      have he : j=i := isolatedLabel_unique c p.1 hjL hiso
      exact he ▸ hjB
    exact (measure_mono hSub).trans (hB i hi p.2)
  · have hE : E=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro books h
      change p∈labeledFreshRecognition (fun j => {z | isolatedLabel c z j})
        (fun j => Cloud.Revised.rawRecognition (fun k => (books j k : Euc m))) U at h
      unfold labeledFreshRecognition at h
      obtain ⟨j,hj,hjL,_⟩ := mem_iUnion₂.1 h
      exact H ⟨j,hj,hjL⟩
    change μ E≤b
    rw [hE,measure_empty]
    exact zero_le

end
end DiffusionLower.Revision20261203
