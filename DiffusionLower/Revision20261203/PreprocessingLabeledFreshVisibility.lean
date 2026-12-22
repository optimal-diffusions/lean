import DiffusionLower.Revision20261203.PreprocessingLabeledJointBorel
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedLaw
import DiffusionLower.Revision20261203.PreprocessingLabeledDenseTest
import DiffusionLower.Cloud.RevisedRecognition

/-! Exact local declarations underlying the conditional reference execution:
the one private retained coordinate is measured under its real truncated
book law, not under the unconditional law or a fresh oracle answer. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I] {r m M : ℕ}

theorem retainedBookLaw_blind_test (hm : 0<m) {β T b k : ℝ}
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (x : Euc m) :
    retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
      {C | x∈Cloud.Revised.rawRecognition (fun k => (C k:Euc m))} ≤
      ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  have h0 := Cloud.Revised.fixed_output_recognition_exponential hm (1:ℝ) k hCard x
  have hRaw (C : Dense.Revised.Book m M) :
      x∈Cloud.Revised.recognition 1 (fun k => (C k:Euc m)) ↔
      x∈Cloud.Revised.rawRecognition (fun k => (C k:Euc m)) := by
    simp [Cloud.Revised.recognition,Cloud.Revised.undilate]
  simp_rw [hRaw] at h0
  have h1 :
      Dense.Revised.bookLaw m M {C | x∈Cloud.Revised.rawRecognition (fun k => (C k:Euc m))} ≤
        ENNReal.ofReal (2*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Dense.Revised.bookLaw m M) _)]
    exact ENNReal.ofReal_le_ofReal h0
  refine (retainedBookLaw_charges_at_most_two _ _ hMass _).trans
    ((mul_le_mul' le_rfl h1).trans_eq ?_)
  rw [← show ENNReal.ofReal 2=2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem iid_books_one_coordinate {X : Type*} [MeasurableSpace X]
    (τ : Measure X) [IsProbabilityMeasure τ] (i : I) {E : Set X} (hE : MeasurableSet E) :
    (Measure.pi (fun _ : I => τ)) {C | C i∈E}=τ E := by
  let F := Function.eval (β:=fun _ : I => X) i
  have h := measurePreserving_eval (fun _ : I => τ) i
  change (Measure.pi (fun _ : I => τ)) (F ⁻¹' E)=τ E
  rw [← Measure.map_apply h.measurable hE,h.map_eq]

def denseFreshVisibility (seen : Finset I) (c : I → Euc r) (T β K E : ℝ)
    (C : I → Dense.Revised.Book m M) : Set (Query (r+m)) :=
  {q | 0<q.1 ∧ q∈actualLabeledUnseenQuerySet C seen c T β K E}

theorem denseFreshVisibility_joint_measurable (hm : 0<m) (hM : 1≤M)
    (seen : Finset I) (c : I → Euc r) (T : ℝ) {β : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) :
    MeasurableSet {p : (I → Dense.Revised.Book m M) × Query (r+m) |
      p.2∈denseFreshVisibility seen c T β K E p.1} := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let S := (I → Dense.Revised.Book m M) × Query (r+m)
  let t : S → ℝ := fun p => p.2.1
  let x : S → Euc m := fun p => (physicalBlockSplit r m p.2.2).2
  let z : S → Euc r := fun p => (physicalBlockSplit r m p.2.2).1
  let qt : S → Query m := fun p => (t p,x p)
  let O : I → S → Euc m := fun i p => Dense.Revised.oracle (p.1 i) β K E (t p) (x p)
  let B := physicalReferenceScoreBorel (Cloud.Revised.reference m) ∘ qt
  have ht : Measurable t := measurable_fst.comp measurable_snd
  have hx : Measurable x := measurable_snd.comp ((physicalBlockSplit r m).continuous.measurable.comp
     (measurable_snd.comp measurable_snd))
  have hz : Measurable z := measurable_fst.comp ((physicalBlockSplit r m).continuous.measurable.comp
     (measurable_snd.comp measurable_snd))
  have hqt : Measurable qt := ht.prodMk hx
  have hB : Measurable B := (physicalReferenceScoreBorel_measurable _).comp hqt
  have hO (i : I) : Measurable (O i) := by
    let X := fun p : S => (p.1 i,qt p)
    let f := fun p : Dense.Revised.Book m M × Query m => Dense.Revised.oracle p.1 β K E p.2.1 p.2.2
    have hC : Measurable (fun p : S => p.1 i) := (measurable_pi_apply i).comp measurable_fst
    have hX : Measurable X := hC.prodMk hqt
    have hf : Measurable f := Dense.Revised.measurable_oracle hm hM hb hb' K E
    change Measurable (f ∘ X)
    exact hf.comp hX
  let F := fun i : I => {p : S | denseLabelSelected c T (z p)=some i} ∩ {p : S | O i p≠B p}
  have hEq : {p : S | p.2∈denseFreshVisibility seen c T β K E p.1}
      = {p : S | 0<t p} ∩ ⋃ i ∉ seen, F i := by
    ext p
    simp only [denseFreshVisibility,actualLabeledUnseenQuerySet,mem_ofPred_eq,mem_inter_iff,mem_iUnion,
      F,t,O,B,Function.comp_apply,qt,z,x]
    constructor
    · rintro ⟨ht',i,hi,hs,ho⟩
      refine ⟨ht',i,hi,hs,?_⟩
      have h := (Dense.PhysicalChannel.exactScore_eq (Cloud.Revised.reference m)
         (Cloud.Revised.memLp_reference hm) ht' (physicalBlockSplit r m p.2.2).2)
      exact ho ∘ fun h' => h'.trans h.symm
    · rintro ⟨ht',i,hi,hs,ho⟩
      refine ⟨ht',i,hi,hs,?_⟩
      have h := (Dense.PhysicalChannel.exactScore_eq (Cloud.Revised.reference m)
         (Cloud.Revised.memLp_reference hm) ht' (physicalBlockSplit r m p.2.2).2)
      exact ho ∘ fun h' => h'.trans h
  rw [hEq]
  exact (measurableSet_lt measurable_const ht).inter (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => ((measurableSet_denseLabelSelected c T i).preimage hz).inter
      (measurableSet_eq_fun (hO i) hB).compl)

theorem denseFreshVisibility_iid_bound (hm : 0<m) (hM : 1≤M) (seen : Finset I)
    (c : I → Euc r) {β K A T b : ℝ}
    (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A^2*β^2*(2:ℝ)^M)
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (q : Query (r+m)) :
    let τ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
    (Measure.pi (fun _ : I => τ))
      {C | q∈denseFreshVisibility seen c T β K (Dense.Revised.budget m A β K) C}
        ≤ENNReal.ofReal (6/K) := by
  classical
  intro τ
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure τ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  by_cases ht : 0<q.1
  · let p := physicalBlockSplit r m q.2
    cases hSel : denseLabelSelected c T p.1 with
    | none =>
      have h : {C : I → Dense.Revised.Book m M | q∈denseFreshVisibility seen c T β K
          (Dense.Revised.budget m A β K) C}=∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro C ⟨_,j,_,hj,_⟩
        change denseLabelSelected c T p.1=some j at hj
        rw [hSel] at hj
        cases hj
      rw [h,measure_empty]
      exact zero_le
    | some i =>
      let E := fun C : Dense.Revised.Book m M =>
        Dense.Revised.oracle C β K (Dense.Revised.budget m A β K) q.1 p.2≠
        exactScore (Cloud.Revised.reference m) q.1 p.2
      have hMeas : MeasurableSet {C | E C} := by
        change MeasurableSet {C | Dense.Revised.oracle C β K (Dense.Revised.budget m A β K) q.1 p.2≠
          exactScore (Cloud.Revised.reference m) q.1 p.2}
        exact (measurableSet_eq_fun ((Dense.Revised.measurable_oracle hm hM hb.le hb' K _).comp
          (measurable_id.prodMk (measurable_const (a:=(q.1,p.2))))) measurable_const).compl
      have hSub : {C : I → Dense.Revised.Book m M | q∈denseFreshVisibility seen c T β K
          (Dense.Revised.budget m A β K) C} ⊆ {C | E (C i)} := by
        rintro C ⟨_,j,_,hj,hc⟩
        have he : j=i := Option.some.inj (hj.symm.trans hSel)
        subst j
        exact hc
      refine (measure_mono hSub).trans ?_
      have hMap := iid_books_one_coordinate τ i hMeas
      change (Measure.pi (fun _ : I => τ)) {C | E (C i)}=τ {C | E C} at hMap
      rw [hMap]
      exact dense_book_retainedLaw_noisy_visible hm hM hb hb' hK
        ht hA₀ hA hSize hMass p.2
  · have h : {C : I → Dense.Revised.Book m M | q∈denseFreshVisibility seen c T β K
        (Dense.Revised.budget m A β K) C}=∅ := by
      ext C
      simp [denseFreshVisibility,ht]
    rw [h,measure_empty]
    exact zero_le

end
end DiffusionLower.Revision20261203
