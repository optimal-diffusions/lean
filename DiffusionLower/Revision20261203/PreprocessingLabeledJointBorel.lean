import DiffusionLower.Revision20261203.PreprocessingLabeledBorelField
import DiffusionLower.Revision20261203.PreprocessingLabeledMaskedOracle

/-! The measurable live and masked oracle on the same query space.
All positive query times use the actual literal score, including values
below terminal variance one; only nonpositive times use the fixed extension. -/

open MeasureTheory Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 800000

variable {I : Type*} [Fintype I] {r m M : ℕ}

def denseMaskedBorel (seen : Finset I) (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (books : I → Dense.Revised.Book m M) (q : Query (r+m)) : Euc (r+m) :=
  if 0<q.1 then
    let p := physicalBlockSplit r m q.2
    let b := physicalReferenceScoreBorel (Cloud.Revised.reference m) (q.1,p.2)
    physical_score_join (denseLabelReferenceScore c q.1 p.1)
      (b+ζ q.1 • ∑ i ∈ seen, ψ (denseLabelWeight c T p.1 i) •
        (Dense.Revised.oracle (books i) β K E q.1 p.2-b))
  else 0

theorem denseMaskedBorel_joint (hm : 0<m) (hM : 1≤M)
    (seen : Finset I) (c : I → Euc r) (T : ℝ)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ : Measurable ψ) (hζ : Measurable ζ) :
    Measurable (fun p : (I → Dense.Revised.Book m M) × Query (r+m) =>
      denseMaskedBorel seen c T β K E ψ ζ p.1 p.2) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let S := (I → Dense.Revised.Book m M) × Query (r+m)
  let z : S → Euc r := fun q => (physicalBlockSplit r m q.2.2).1
  let x : S → Euc m := fun q => (physicalBlockSplit r m q.2.2).2
  let t : S → ℝ := fun q => q.2.1
  let qZ : S → Query r := fun q => (t q,z q)
  let qT : S → Query r := fun q => (T,z q)
  let qX : S → Query m := fun q => (t q,x q)
  let b := physicalReferenceScoreBorel (Cloud.Revised.reference m) ∘ qX
  have hz : Measurable z := measurable_fst.comp ((physicalBlockSplit r m).continuous.measurable.comp
    (measurable_snd.comp measurable_snd))
  have hx : Measurable x := measurable_snd.comp ((physicalBlockSplit r m).continuous.measurable.comp
    (measurable_snd.comp measurable_snd))
  have ht : Measurable t := measurable_fst.comp measurable_snd
  have hqZ : Measurable qZ := ht.prodMk hz
  have hqT : Measurable qT := measurable_const.prodMk hz
  have hqX : Measurable qX := ht.prodMk hx
  have hB : Measurable b := (physicalReferenceScoreBorel_measurable _).comp hqX
  let P := fun i : I => fun q : S => ψ (denseLabelWeight c T (z q) i)
  have hP (i : I) : Measurable (P i) := by
    let g := fun w : Query r => denseLabelWeight c w.1 w.2 i
    change Measurable ((ψ ∘ g) ∘ qT)
    exact (hψ.comp (denseLabelWeight_joint_measurable c i)).comp hqT
  let u : I → S → Euc m := fun i q => Dense.Revised.oracle (q.1 i) β K E (t q) (x q)
  have hU (i : I) : Measurable (u i) := by
    let X : S → Dense.Revised.Book m M × Query m := fun p => (p.1 i,qX p)
    have hPj : Measurable (fun p : S => p.1 i) := (measurable_pi_apply i).comp measurable_fst
    have hX : Measurable X := hPj.prodMk hqX
    let U := fun p : Dense.Revised.Book m M × Query m => Dense.Revised.oracle p.1 β K E p.2.1 p.2.2
    have hU : Measurable U := Dense.Revised.measurable_oracle hm hM hb hb' K E
    change Measurable (U ∘ X)
    exact hU.comp hX
  let A := (fun q : Query r => denseLabelReferenceScore c q.1 q.2) ∘ qZ
  let V := fun q : S => ∑ i ∈ seen, P i q • (u i q-b q)
  let B := fun q : S => b q+ζ (t q) • V q
  have hA : Measurable A := (denseLabelReferenceScore_joint_measurable c).comp hqZ
  have hV : Measurable V := Finset.measurable_sum _ (fun i _ => (hP i).smul ((hU i).sub hB))
  have hBV : Measurable B := hB.add ((hζ.comp ht).smul hV)
  have hJ : Measurable (fun q => physical_score_join (A q) (B q)) := by
    unfold physical_score_join
    exact (physicalBlockSplitIsometry r m).symm.continuous.measurable.comp
      ((MeasurableEquiv.toLp 2 _).measurable.comp (hA.prodMk hBV))
  change Measurable (fun q : S => if 0<t q then physical_score_join (A q) (B q) else 0)
  exact hJ.ite (measurableSet_lt measurable_const ht) measurable_const

theorem denseMaskedBorel_eq_native (hm : 0<m) (seen : Finset I) (c : I → Euc r)
    (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (books : I → Dense.Revised.Book m M)
    (q : Query (r+m)) (hq : 0<q.1) :
    denseMaskedBorel seen c T β K E ψ ζ books q =
      actualLabeledDenseMaskedField books seen c T β K E ψ ζ q.1 q.2 := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let p := physicalBlockSplit r m q.2
  let f := fun b : Euc m => physical_score_join (denseLabelReferenceScore c q.1 p.1)
    (b+ζ q.1 • ∑ i ∈ seen, ψ (denseLabelWeight c T p.1 i) •
      (Dense.Revised.oracle (books i) β K E q.1 p.2-b))
  simp only [denseMaskedBorel,ite_eq_left hq]
  apply congrArg f
  exact (Dense.PhysicalChannel.exactScore_eq (Cloud.Revised.reference m)
    (Cloud.Revised.memLp_reference hm) hq p.2).symm

theorem denseMaskedBorel_eq_on_books (hm : 0<m) (seen : Finset I) (c : I → Euc r)
    (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (X Y : I → Dense.Revised.Book m M)
    (h : ∀ i ∈ seen, X i=Y i) (q : Query (r+m)) :
    denseMaskedBorel seen c T β K E ψ ζ X q=denseMaskedBorel seen c T β K E ψ ζ Y q := by
  by_cases hq : 0<q.1
  · simp only [denseMaskedBorel_eq_native hm _ _ _ _ _ _ _ _ _ _ hq]
    exact actualLabeledDenseMasked_eq_of_seen_books X Y seen h c T β K E ψ ζ q.1 q.2
  · simp [denseMaskedBorel,hq]

theorem denseMaskedBorel_live_one_read (seen : Finset I) (c : I → Euc r)
    (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (hψ : ∀ w≤1/2, ψ w=0)
    (X Y : I → Dense.Revised.Book m M) (q : Query (r+m))
    (h : ∀ i, denseLabelSelected c T (physicalBlockSplit r m q.2).1 = some i → X i=Y i) :
    denseMaskedBorel seen c T β K E ψ ζ X q=denseMaskedBorel seen c T β K E ψ ζ Y q := by
  classical
  by_cases hq : 0<q.1
  · simp only [denseMaskedBorel,ite_eq_left hq]
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hW : 1/2<denseLabelWeight c T (physicalBlockSplit r m q.2).1 i
    · rw [h i ((denseLabelSelected_eq_some c T _ i).2 hW)]
    · simp only [hψ _ (le_of_not_gt hW),zero_smul]
  · simp [denseMaskedBorel,hq]

theorem denseMaskedBorel_pick_fiber (c : I → Euc r) (T : ℝ) (i : I) :
    MeasurableSet {q : Query (r+m) | denseLabelSelected c T (physicalBlockSplit r m q.2).1=some i} :=
  (measurableSet_denseLabelSelected c T i).preimage
    (measurable_fst.comp ((physicalBlockSplit r m).continuous.measurable.comp measurable_snd))

end
end DiffusionLower.Revision20261203
