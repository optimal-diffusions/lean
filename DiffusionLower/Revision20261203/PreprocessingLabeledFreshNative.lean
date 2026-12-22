import DiffusionLower.Revision20261203.PreprocessingLabeledFreshVisibility
import DiffusionLower.Revision20261203.PreprocessingFreshRecognition
import DiffusionLower.Revision20261203.PreprocessingActualExposure

/-! Same fixed exposed history, fresh independent hidden books, and
the actual positive-time Borel oracle used by Remark 3.8. -/
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1000000

variable {I : Type*} [Fintype I] {r m M : ℕ}

theorem denseFreshLive_eq_masked_off_visibility [DecidableEq I] (hm : 0<m) (seen : Finset I) (c : I → Euc r)
    (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (hψ : ∀ w≤1/2, ψ w=0)
    (X Y : I → Dense.Revised.Book m M) (q : Query (r+m))
    (hq : q∉denseFreshVisibility seen c T β K E Y) :
    denseMaskedBorel Finset.univ c T β K E ψ ζ (keepExposed seen X Y) q
       =denseMaskedBorel seen c T β K E ψ ζ X q := by
  classical
  by_cases ht : 0<q.1
  · rw [denseMaskedBorel_eq_native hm _ _ _ _ _ _ _ _ _ _ ht,
      denseMaskedBorel_eq_native hm _ _ _ _ _ _ _ _ _ _ ht]
    have hNo : q∉actualLabeledUnseenQuerySet (keepExposed seen X Y) seen c T β K E := by
      rintro ⟨i,hi,hs,ho⟩
      exact hq ⟨ht,i,hi,hs,by simpa only [keepExposed,hi,ite_false] using ho⟩
    have h := actualLabeledDense_eq_masked_off_unseen (keepExposed seen X Y) seen c T β K E ψ ζ hψ q hNo
    rw [actualLabeledDenseMasked_eq_of_seen_books (keepExposed seen X Y) X seen
      (fun i hi => by simp [keepExposed,hi]) c T β K E ψ ζ q.1 q.2] at h
    simpa only [actualLabeledDenseMaskedField,actualLabeledDenseField,
      actualLabeledDenseApprox] using h
  · simp [denseMaskedBorel,ht]

theorem denseUnseenTest_joint_measurable (c : I → Euc r) (U : Finset I) :
    MeasurableSet {p : (I → Dense.Revised.Book m M) × Euc (r+m) | p.2∈denseUnseenTest c p.1 U} := by
  classical
  let S := (I → Dense.Revised.Book m M) × Euc (r+m)
  let z := fun p : S => (physicalBlockSplit r m p.2).1
  let x := fun p : S => (physicalBlockSplit r m p.2).2
  have hz : Measurable z := measurable_fst.comp ((physicalBlockSplit r m).continuous.measurable.comp measurable_snd)
  have hx : Measurable x := measurable_snd.comp ((physicalBlockSplit r m).continuous.measurable.comp measurable_snd)
  let E := fun i : I => {p : S | isolatedLabel c (z p) i} ∩
    {p : S | x p∈Cloud.Revised.rawRecognition (fun k => (p.1 i k:Euc m))}
  have hEq : {p : S | p.2∈denseUnseenTest c p.1 U}= ⋃ i ∈ U, E i := by
    ext p
    simp [denseUnseenTest,labeledFreshRecognition,E,z,x]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro _
  apply ((measurableSet_isolatedLabel c i).preimage hz).inter
  let F := fun p : S => ((fun k => (p.1 i k:Euc m)),x p)
  have hW : Measurable (fun p : S => fun k => (p.1 i k:Euc m)) := by
    apply Measurable.of_eval
    intro k
    exact measurable_subtype_coe.comp ((measurable_pi_apply k).comp
      ((measurable_pi_apply i).comp measurable_fst))
  have hP := (Cloud.Revised.measurableSet_joint_recognition (ι:=Dense.WordIndex M) (1:ℝ)).preimage
    (show Measurable F from hW.prodMk hx)
  simpa [F,Cloud.Revised.recognition,Cloud.Revised.undilate,preimage] using hP

omit [Fintype I] in
theorem denseUnseenTest_eq_kept_books [DecidableEq I] (c : I → Euc r)
    (seen U : Finset I) (hU : ∀ i∈U, i∉seen) (X Y : I → Dense.Revised.Book m M) :
    denseUnseenTest c (keepExposed seen X Y) U=denseUnseenTest c Y U := by
  classical
  ext y
  simp only [denseUnseenTest,mem_preimage,labeledFreshRecognition,mem_iUnion,mem_prod]
  exact exists_congr fun i => exists_congr fun hi => by simp [keepExposed,hU i hi]

theorem iid_retained_denseUnseenTest_blind (c : I → Euc r) (U : Finset I)
    (hm : 0<m) {β T b k : ℝ}
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (y : Euc (r+m)) :
    let τ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
    (Measure.pi (fun _ : I => τ)) {C | y∈denseUnseenTest c C U}≤
      ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  intro τ
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure τ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  apply actual_labeled_test_blind_from_single_book c U
  intro i hi x
  let F := fun w : Dense.Revised.Book m M => ((fun k => (w k:Euc m)),x)
  have hF : Measurable F := by
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval
    intro k
    exact measurable_subtype_coe.comp (measurable_pi_apply k)
  have hMeas : MeasurableSet {w : Dense.Revised.Book m M |
      x∈Cloud.Revised.rawRecognition (fun j => (w j:Euc m))} := by
    have hP := (Cloud.Revised.measurableSet_joint_recognition (ι:=Dense.WordIndex M) (1:ℝ)).preimage hF
    simpa [F,Cloud.Revised.recognition,Cloud.Revised.undilate,preimage] using hP
  have hMap := iid_books_one_coordinate τ i hMeas
  change (Measure.pi (fun _ : I => τ)) {books | x∈Cloud.Revised.rawRecognition
    (fun j => (books i j:Euc m))}=τ {w | x∈Cloud.Revised.rawRecognition (fun j => (w j:Euc m))} at hMap
  rw [hMap]
  exact retainedBookLaw_blind_test hm hCard hMass x

theorem measurable_family_query_count {X Q R Ω O : Type*}
    [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace Ω] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) (F : X → Q → R)
    (hF : Measurable (fun p : X × Q => F p.1 p.2)) :
    Measurable (fun p : X × Ω => A.queryCount (F p.1) p.2) := by
  classical
  change Measurable (fun p : X × Ω => ∑' n : ℕ, if A.Active (F p.1) p.2 n then 1 else 0)
  exact Measurable.tsum (fun n => measurable_const.ite
    (A.measurableSet_active hF n) measurable_const)

theorem dense_actual_fresh_recognition_native [DecidableEq I]
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (A : Algorithm Ω (Query (r+m)) (Euc (r+m)) (Euc (r+m)))
    (ν : Measure S) [IsProbabilityMeasure ν] (seed : S → Ω) (hSeed : Measurable seed)
    (X : S → I → Dense.Revised.Book m M) (hX : Measurable X)
    (seen : Finset I) (c : I → Euc r) (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0)
    {q : ℝ≥0∞} :
    let E := Dense.Revised.budget m A₀ β K
    let B := I → Dense.Revised.Book m M
    let τ := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let hid := fun p : S × B => denseMaskedBorel Finset.univ c T β K E ψ ζ (keepExposed seen (X p.1) p.2)
    (∫⁻ p : S × B, A.queryCount (hid p) (seed p.1) ∂ν.prod τ)≤q →
    (ν.prod τ) {p : S × B | A.result (hid p) (seed p.1) ∈ denseUnseenTest c p.2 (Finset.univ \ seen)}≤
      6 * ENNReal.ofReal (6/K) * q + ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  intro E B τ hid hq
  let μ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure μ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  let _ : IsProbabilityMeasure τ := Measure.pi.instIsProbabilityMeasure _
  let ref := fun s => denseMaskedBorel seen c T β K E ψ ζ (X s)
  let W : B → Set (Query (r+m)) := denseFreshVisibility (M:=M) seen c T β K E
  let U : Finset I := Finset.univ \ seen
  have hHide : Measurable (fun p : S × B => keepExposed seen (X p.1) p.2) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i∈seen
    · simp only [keepExposed,hi,ite_true]
      exact (measurable_pi_apply i).comp (hX.comp measurable_fst)
    · simp only [keepExposed,hi,ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
  let d : Finset I → B × Query (r+m) → Euc (r+m) := fun J p => denseMaskedBorel J c T β K E ψ ζ p.1 p.2
  have hd (J : Finset I) : Measurable (d J) :=
    denseMaskedBorel_joint hm hM J c T hb.le hb' K E ψ ζ hψ hζ
  have hReal : Measurable (fun p : (S × B) × Query (r+m) => hid p.1 p.2) := by
    let F : (S × B) × Query (r+m) → B × Query (r+m) := fun p => (keepExposed seen (X p.1.1) p.1.2,p.2)
    have hF : Measurable F := (hHide.comp measurable_fst).prodMk measurable_snd
    change Measurable (d Finset.univ ∘ F)
    exact (hd _).comp hF
  have hRef : Measurable (fun p : S × Query (r+m) => ref p.1 p.2) := by
    let F : S × Query (r+m) → B × Query (r+m) := fun p => (X p.1,p.2)
    have hF : Measurable F := (hX.comp measurable_fst).prodMk measurable_snd
    change Measurable (d seen ∘ F)
    exact (hd _).comp hF
  have hW : MeasurableSet {p : B × Query (r+m) | p.2∈W p.1} :=
    denseFreshVisibility_joint_measurable hm hM seen c T hb.le hb' K E
  have hBlind (o : Euc (r+m)) : τ {y | o∈denseUnseenTest c y U}≤
      ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) :=
    iid_retained_denseUnseenTest_blind c U hm hCard hMass o
  have hCount : Measurable (fun p : S × B => A.queryCount (hid p) (seed p.1)) := by
    let f : (S × B) × Ω → ℝ≥0∞ := fun p => A.queryCount (hid p.1) p.2
    let F : S × B → (S × B) × Ω := fun p => (p,seed p.1)
    have hf : Measurable f := measurable_family_query_count A hid hReal
    have hF : Measurable F := measurable_id.prodMk (hSeed.comp measurable_fst)
    change Measurable (f ∘ F)
    exact hf.comp hF
  have hHit : MeasurableSet {p : S × B | ∃ n, A.Active (ref p.1) (seed p.1) n ∧
        A.nthQuery (ref p.1) (seed p.1) n∈W p.2} := by
    have hEq : {p : S × B | ∃ n, A.Active (ref p.1) (seed p.1) n ∧
        A.nthQuery (ref p.1) (seed p.1) n∈W p.2} =
      ⋃ n : ℕ, {p : S × B | A.Active (ref p.1) (seed p.1) n} ∩
        {p : S × B | A.nthQuery (ref p.1) (seed p.1) n∈W p.2} := by
      ext p
      simp
    rw [hEq]
    apply MeasurableSet.iUnion
    intro n
    let f : S × B → S × Ω := fun p => (p.1,seed p.1)
    have hf : Measurable f := measurable_fst.prodMk (hSeed.comp measurable_fst)
    have h1 := (A.measurableSet_active hRef n).preimage hf
    let v : S × Ω → Query (r+m) := fun p => A.nthQuery (ref p.1) p.2 n
    have hv : Measurable v := A.measurable_nthQuery hRef n
    let g : S × B → B × Query (r+m) := fun p => (p.2,v (f p))
    have hg : Measurable g := measurable_snd.prodMk (hv.comp hf)
    have h2 := hW.preimage hg
    exact h1.inter h2
  have hDetect : MeasurableSet {p : S × B | A.result (ref p.1) (seed p.1)∈denseUnseenTest c p.2 U} := by
    let f : S × B → S × Ω := fun p => (p.1,seed p.1)
    let Aout : S × Ω → Euc (r+m) := fun p => A.result (ref p.1) p.2
    let g : S × B → B × Euc (r+m) := fun p => (p.2,Aout (f p))
    have hF : Measurable f := measurable_fst.prodMk (hSeed.comp measurable_fst)
    have hAout : Measurable Aout := A.measurable_result hRef
    have hG : Measurable g := measurable_snd.prodMk (hAout.comp hF)
    let D : Set (B × Euc (r+m)) := {p | p.2∈denseUnseenTest c p.1 U}
    have hD : MeasurableSet D := denseUnseenTest_joint_measurable c U
    change MeasurableSet (g ⁻¹' D)
    exact hD.preimage hG
  have hWM (t : Query (r+m)) : MeasurableSet {y : B | t∈W y} := by
    let g : B → B × Query (r+m) := fun y => (y,t)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    change MeasurableSet (g ⁻¹' {p : B × Query (r+m) | p.2∈W p.1})
    exact hW.preimage hg
  have hVis (t : Query (r+m)) : τ {y : B | t∈W y}≤ENNReal.ofReal (6/K) :=
    denseFreshVisibility_iid_bound hm hM seen c hb hb' hK hA₀ hA hSize hMass t
  have hMatch (s : S) (y : B) (t : Query (r+m)) (ht : t∉W y) : hid (s,y) t=ref s t :=
    denseFreshLive_eq_masked_off_visibility hm seen c T β K E ψ ζ hψ0 (X s) y t ht
  let W' : S → B → Set (Query (r+m)) := fun _ => W
  let test : S → B → Euc (r+m) → Prop := fun _ y o => o∈denseUnseenTest c y U
  let hid' : S → B → Query (r+m) → Euc (r+m) := fun s y => hid (s,y)
  exact fresh_recognition_charged_to_actual_queries A seed ν τ ref hid' W' test hMatch
    (fun _ t => hWM t) (fun _ t => hVis t) (fun _ o => hBlind o) hCount hHit hDetect hq

end
end DiffusionLower.Revision20261203
