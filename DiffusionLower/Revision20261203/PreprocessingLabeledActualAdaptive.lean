import DiffusionLower.Revision20261203.PreprocessingLabeledDataExposure
import DiffusionLower.Revision20261203.PreprocessingLabeledMovingHistory
import DiffusionLower.Revision20261203.PreprocessingExposureAveraging

/-! Bound the actual fresh hit after arbitrary adaptive preprocessing
on the true labeled prior, for each fixed value of the independent
training, offline and fresh seeds. No conditional upper bound on the
cost is assumed. The RHS uses exactly the same true fresh cost, so it
can subsequently be averaged over these independent seeds. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3300000

variable {I : Type*} [Fintype I] [DecidableEq I] {r m M N : ℕ}

theorem dense_actual_fresh_recognition_after_offline {Ω Λ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (Query (r+m)) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (Query (r+m)) (Euc (r+m)) (Euc (r+m)))
    (latent : Fin N → denseTrainingRowSeed I r m M) (time : Fin N → ℝ) (ω : Ω) (ωf : Λ)
    (c : I → Euc r) (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0) :
    let E := Dense.Revised.budget m A₀ β K
    let B := I → Dense.Revised.Book m M
    let P := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let oracle := denseMaskedBorel Finset.univ c T β K E ψ ζ
    let j := fun i => (latent i).1.1
    let data := actualDenseDataset c time latent
    let pick := fun q : Query (r+m) => denseLabelSelected c T (physicalBlockSplit r m q.2).1
    let exposed := fun x => exposedThroughOffline A j ω (data x) (oracle x) pick
    let seed := fun x => ((data x,A.result (oracle x) (data x,ω)),ωf)
    P {x : B | F.result (oracle x) (seed x)∈denseUnseenTest c x (Finset.univ \ exposed x)}≤
      6*ENNReal.ofReal (6/K)*(∫⁻ x : B, F.queryCount (oracle x) (seed x) ∂P)+
        ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  classical
  intro E B P oracle j data pick exposed seed
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let μ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure μ := retainedBookLaw_probability _ _
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass)) (measure_ne_top _ _)
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hD : Measurable data := actualDenseDataset_measurable_books c time latent
  have hO : Measurable (fun p : B × Query (r+m) => oracle p.1 p.2) :=
    denseMaskedBorel_joint hm hM Finset.univ c T hb.le hb' K E ψ ζ hψ hζ
  have hPick (i : I) : MeasurableSet {q | pick q=some i} := denseMaskedBorel_pick_fiber c T i
  have hReply (X Y : B) (q : Query (r+m)) (h : ∀ i, pick q=some i → Y i=X i) :
      oracle Y q=oracle X q :=
    denseMaskedBorel_live_one_read Finset.univ c T β K E ψ ζ hψ0 Y X q h
  have hData (X Y : B) (h : ∀ i, Y (j i)=X (j i)) : data Y=data X :=
    actualDenseDataset_stable c time latent X Y h
  have hE (J : Finset I) : MeasurableSet {x : B | exposed x=J} :=
    exposedThroughOffline_measurableCells A j ω data oracle pick hD hO hPick J
  have hState (X Y : B) (h : ∀ i∈exposed X, Y i=X i) :
      exposed Y=exposed X ∧ seed Y=seed X := by
    obtain ⟨hd,he,hs⟩ := exposedThroughOffline_replacement A j ω data oracle pick hData hReply h
    exact ⟨he,Prod.ext (Prod.ext hd hs) rfl⟩
  let p₀ := fun x : B => (x,(data x,ω))
  have hP₀ : Measurable p₀ := measurable_id.prodMk (hD.prodMk measurable_const)
  let out₀ := fun p : B × ((Fin N → Euc (r+m)) × Ω) => A.result (oracle p.1) p.2
  have hOut₀ : Measurable out₀ := A.measurable_result hO
  have hSeed : Measurable seed := by
    change Measurable (fun x : B => ((data x,out₀ (p₀ x)),ωf))
    exact (hD.prodMk (hOut₀.comp hP₀)).prodMk measurable_const
  let p₁ := fun x : B => (x,seed x)
  have hP₁ : Measurable p₁ := measurable_id.prodMk hSeed
  let N₁ := fun x : B => F.queryCount (oracle x) (seed x)
  let R₁ := fun x : B => F.result (oracle x) (seed x)
  have hN₁ : Measurable N₁ := by
    let f := fun p : B × (((Fin N → Euc (r+m)) × S) × Λ) => F.queryCount (oracle p.1) p.2
    have hf : Measurable f := measurable_family_query_count F oracle hO
    change Measurable (f ∘ p₁)
    exact hf.comp hP₁
  have hR₁ : Measurable R₁ := by
    let f := fun p : B × (((Fin N → Euc (r+m)) × S) × Λ) => F.result (oracle p.1) p.2
    have hf : Measurable f := F.measurable_result hO
    change Measurable (f ∘ p₁)
    exact hf.comp hP₁
  let G := {x : B | R₁ x∈denseUnseenTest c x (Finset.univ \ exposed x)}
  have hG : MeasurableSet G := by
    let V := fun J : Finset I => {p : B × Euc (r+m) | p.2∈denseUnseenTest c p.1 (Finset.univ \ J)}
    let p₁ := fun x : B => (x,R₁ x)
    have hp₁ : Measurable p₁ := measurable_id.prodMk hR₁
    have hEq : G=⋃ J : Finset I, {x : B | exposed x=J} ∩ p₁ ⁻¹' V J := by
      ext x
      simp only [G,V,p₁,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨exposed x,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [hEq]
    apply MeasurableSet.iUnion
    intro J
    have hV : MeasurableSet (V J) := denseUnseenTest_joint_measurable c _
    exact (hE J).inter (hV.preimage hp₁)
  let K' := fun z : B × B => keepExposed (exposed z.1) z.1 z.2
  have hK' (z : B × B) : exposed (K' z)=exposed z.1 ∧ seed (K' z)=seed z.1 := by
    exact hState _ _ (fun i hi => by simp [K',keepExposed,hi])
  have hK'' (z : B × B) :
      denseUnseenTest c (K' z) (Finset.univ \ exposed (K' z)) =
        denseUnseenTest c z.2 (Finset.univ \ exposed z.1) := by
    rw [(hK' z).1]
    exact denseUnseenTest_eq_kept_books c (exposed z.1) _
      (fun i hi => (Finset.mem_sdiff.1 hi).2) z.1 z.2
  have hCosts :
      (∫⁻ x : B, N₁ x ∂P) = ∫⁻ z : B × B, F.queryCount (oracle (K' z)) (seed z.1) ∂P.prod P := by
    rw [lintegral_adaptive_unexposed_replacement (fun _ : I => μ) exposed hE (fun X Y h => (hState X Y h).1)
      N₁ hN₁]
    apply lintegral_congr
    intro z
    change F.queryCount (oracle (K' z)) (seed (K' z))=_
    rw [(hK' z).2]
  have hHits :
      P G = (P.prod P) {z : B × B | F.result (oracle (K' z)) (seed z.1)∈
        denseUnseenTest c z.2 (Finset.univ \ exposed z.1)} := by
    rw [measure_adaptive_unexposed_replacement (fun _ : I => μ) exposed hE
      (fun X Y h => (hState X Y h).1) G hG]
    congr 1
    ext z
    change F.result (oracle (K' z)) (seed (K' z))∈
      denseUnseenTest c (K' z) (Finset.univ \ exposed (K' z)) ↔ _
    rw [(hK' z).2,hK'' z]
    rfl
  change P G≤6*ENNReal.ofReal (6/K)*(∫⁻ x : B, N₁ x ∂P)+_
  rw [hHits]
  exact dense_actual_fresh_recognition_moving_history F P seed hSeed id measurable_id exposed hE c
    hm hM hb hb' hK hA₀ hA hSize hCard hMass ψ ζ hψ hζ hψ0 (le_of_eq hCosts.symm)

end
end DiffusionLower.Revision20261203
