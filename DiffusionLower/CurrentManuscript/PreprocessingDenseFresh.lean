import DiffusionLower.CurrentManuscript.FreshRecognitionTwo
import DiffusionLower.Revision20261203.PreprocessingLabeledFreshNative

/-! Current dense codebooks after a frozen exposure history, with the literal 4v coefficient. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1000000
variable {I : Type*} [Fintype I] {r m M : ℕ}

theorem current_dense_fresh_recognition_native [DecidableEq I]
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
      ENNReal.ofReal (4*min 1 (3/K)) * q + ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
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
  have hv0 : 0 ≤ min (1:ℝ) (3/K) := le_min (by norm_num) (by positivity)
  have hVis2 (t : Query (r+m)) : τ {y : B | t∈W y} ≤ ENNReal.ofReal (2*min 1 (3/K)) := by
    by_cases hh : 3/K ≤ (1:ℝ)
    · simpa only [min_eq_right hh,show 2*(3/K)=6/K by ring] using hVis t
    · apply (prob_le_one : τ {y : B | t∈W y} ≤ 1).trans
      rw [min_eq_left (le_of_not_ge hh)]
      norm_num
  have hh := fresh_recognition_two A seed ν τ ref hid' W' test hMatch (mul_nonneg (by norm_num) hv0)
    (fun _ t => hWM t) (fun _ t => hVis2 t) (fun _ o => hBlind o) hCount hHit hDetect hq
  simpa only [show 2*(2*min (1:ℝ) (3/K))=4*min 1 (3/K) by ring] using hh

end DiffusionLower.CurrentManuscript
