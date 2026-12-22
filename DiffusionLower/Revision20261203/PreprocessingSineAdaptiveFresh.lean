import DiffusionLower.Revision20261203.PreprocessingSineAdaptiveTraining
import DiffusionLower.Revision20261203.PreprocessingSineSignedAverage
import DiffusionLower.Revision20261203.PreprocessingExposureAveraging

/-! Actual fresh signed test after arbitrary adaptive preprocessing in
the small-smoothing experiment. Integrating the signed test after the
measure-preserving unexposed-book replacement is essential; changing
only its marginal recognition probability would not prove this bound. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4400000

variable {r k N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem integral_adaptive_unexposed_replacement {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (exposed : (I → X) → Finset I) (hMeas : ∀ J, MeasurableSet {x | exposed x=J})
    (hStable : ∀ x y : I → X, (∀ i ∈ exposed x, y i=x i) → exposed y=exposed x)
    (F : (I → X) → ℝ) (hF : Measurable F) :
    let P := Measure.pi ν
    (∫ x, F x ∂P)=∫ z : (I → X) × (I → X), F (keepExposed (exposed z.1) z.1 z.2) ∂P.prod P := by
  intro P
  let K := fun z : (I → X) × (I → X) => swapUnexposed (exposed z.1) z
  have hK : MeasurePreserving K (P.prod P) (P.prod P) :=
    adaptive_unexposed_swap_preserves_product ν exposed hMeas hStable
  have hfst : MeasurePreserving (Prod.fst : (I → X) × (I → X) → I → X) (P.prod P) P :=
    measurePreserving_fst
  let g : (I → X) × (I → X) → (I → X) := Prod.fst ∘ K
  have hg : MeasurePreserving g (P.prod P) P := hfst.comp hK
  change _ = ∫ z, F (g z) ∂P.prod P
  rw [← integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable,hg.map_eq]

theorem sine_signed_test_unseen_kept_eq (W : Fin k → ℝ) (δ : ℝ) (seen : Finset (Orthant r))
    (X Y : SineBooks r k) (z : SineReply r) :
    sineLatentSignedTest W δ (Finset.univ \ seen) (keepExposed seen X Y) z=
      sineLatentSignedTest W δ (Finset.univ \ seen) Y z := by
  unfold sineLatentSignedTest sineSignedTest
  by_cases H : trueOrthant z.1∈(Finset.univ \ seen)
  · simp only [ite_eq_left H,keepExposed,ite_eq_right ((Finset.mem_sdiff.1 H).2)]
  · simp only [ite_eq_right H]

theorem actual_sine_fresh_signed_count_after_offline
    (A : Algorithm ((Fin N → SineReply r) × Ω) (SineQuery r) (SineReply r) S)
    (F : Algorithm (((Fin N → SineReply r) × S) × Λ) (SineQuery r) (SineReply r) (SineReply r))
    (time : Fin N → ℝ) (latent : Fin N → SineNoisyTrainingLatent r)
    (ω : Ω) (ωf : Λ) (δ : ℝ) {h : ℝ} (hh : 0<h) (T : ℝ)
    {lo hi M B : ℝ} (hLo : 0<lo) (hHi : 0<hi) (hM : 0<M) (hB : 1<B)
    (hSep : hi<B*lo) (hk : 0<k) :
    let P := Measure.pi (fun _ : Orthant r => sineParameterLaw k)
    let oracle := sineMaskedSplitScore h T lo hi M B Finset.univ
    let W := fun i : Fin k => M*B^(i:ℕ)
    let j := fun i => trueOrthant (latent i).1.1
    let data := actualSineDataset h W time latent
    let pick := fun q => some (sineOracleIndex q)
    let expose := fun X => exposedThroughOffline A j ω (data X) (oracle X) pick
    let seed := fun X => ((data X,A.result (oracle X) (data X,ω)),ωf)
    let q := ∫⁻ X, F.queryCount (oracle X) (seed X) ∂P
    q≠∞ →
    (∫ X, sineLatentSignedTest W δ (Finset.univ \ expose X) X (F.result (oracle X) (seed X)) ∂P)≤
      2*(6*(k:ℝ≥0∞)⁻¹*q).toReal := by
  classical
  intro P oracle W j data pick expose seed q hFinite
  let _ := sineParameterLaw_probability hk
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let Bk := SineBooks r k
  let μ := sineParameterLaw k
  have hData : Measurable data := by
    let f := fun p : Bk × (Fin N → SineNoisyTrainingLatent r) => actualSineDataset h W time p.2 p.1
    have hf : Measurable f := actualSineDataset_joint_measurable h W time
    change Measurable (f ∘ (fun X => (X,latent)))
    exact hf.comp (measurable_id.prodMk measurable_const)
  have hO : Measurable (fun p : Bk × SineQuery r => oracle p.1 p.2) :=
    sineMaskedSplitScore_joint_measurable h T lo hi M B _
  have hPick (i : Orthant r) : MeasurableSet {q | pick q=some i} := by
    have he : {q | pick q=some i} = sineOracleIndex ⁻¹' {i} := by ext q; simp [pick]
    rw [he]
    exact sineOracleIndex_measurable (measurableSet_singleton _)
  have hD (X Y : Bk) (hY : ∀ i, Y (j i)=X (j i)) : data Y=data X :=
    actualSineDataset_one_training_label hh _ _ _ _ _ hY
  have hQ (X Y : Bk) (q : SineQuery r) (hY : ∀ i, pick q=some i → Y i=X i) :
      oracle Y q=oracle X q := sineMaskedSplitScore_one_read h T lo hi M B _ _ _ q
        (fun _ => hY (sineOracleIndex q) rfl)
  have hE (J : Finset (Orthant r)) : MeasurableSet {X : Bk | expose X=J} :=
    exposedThroughOffline_measurableCells A j ω data oracle pick hData hO hPick J
  have hState (X Y : Bk) (hY : ∀ i∈expose X, Y i=X i) :
      expose Y=expose X ∧ seed Y=seed X := by
    obtain ⟨hd,he,hs⟩ := exposedThroughOffline_replacement A j ω data oracle pick hD hQ hY
    exact ⟨he,Prod.ext (Prod.ext hd hs) rfl⟩
  let cost := fun X : Bk => F.queryCount (oracle X) (seed X)
  let out := fun X : Bk => F.result (oracle X) (seed X)
  have hCost : Measurable cost := measurable_of_countable _
  have hOut : Measurable out := measurable_of_countable _
  let payoff := fun X : Bk => sineLatentSignedTest W δ (Finset.univ \ expose X) X (out X)
  have hPay : Measurable payoff := measurable_of_countable _
  let KP := fun z : Bk × Bk => keepExposed (expose z.1) z.1 z.2
  have hK (z : Bk × Bk) : expose (KP z)=expose z.1 ∧ seed (KP z)=seed z.1 :=
    hState _ _ (fun i hi => by simp [KP,keepExposed,hi])
  let nextCost : Bk × Bk → ℝ≥0∞ := fun z => F.queryCount (oracle (KP z)) (seed z.1)
  let nextPay : Bk × Bk → ℝ := fun z =>
    sineLatentSignedTest W δ (Finset.univ \ expose z.1) z.2 (F.result (oracle (KP z)) (seed z.1))
  have hfC : Measurable nextCost := measurable_of_countable _
  have hfP : Measurable nextPay := measurable_of_countable _
  have hBudget : q=∫⁻ z, nextCost z ∂P.prod P := by
    change (∫⁻ X, cost X ∂P)=_
    rw [lintegral_adaptive_unexposed_replacement (fun _ : Orthant r => μ) expose hE
      (fun X Y H => (hState X Y H).1) cost hCost]
    apply lintegral_congr
    intro z
    change F.queryCount (oracle (KP z)) (seed (KP z))=_
    rw [(hK z).2]
  have hPay' : (∫ X, payoff X ∂P)=∫ z, nextPay z ∂P.prod P := by
    rw [integral_adaptive_unexposed_replacement (fun _ : Orthant r => μ) expose hE
      (fun X Y H => (hState X Y H).1) payoff hPay]
    apply integral_congr_ae
    filter_upwards [] with z
    change sineLatentSignedTest W δ (Finset.univ \ expose (KP z)) (KP z)
      (F.result (oracle (KP z)) (seed (KP z)))=_
    rw [(hK z).1,(hK z).2]
    exact sine_signed_test_unseen_kept_eq W δ (expose z.1) z.1 z.2 _
  change (∫ X, payoff X ∂P)≤_
  rw [hPay',hBudget]
  apply averaged_signed_test_charges_finite_expected_cost P P nextPay hfP
    (fun z => sineSignedTest_abs_le_one _ _ _ _ _) nextCost hfC hk
  · exact hBudget ▸ hFinite
  · intro X q₀ hFinite₀
    exact actual_sine_fresh_signed_count_one_history F (seed X) X (expose X) δ h T hLo hHi hM hB hSep hk hFinite₀

end
end DiffusionLower.Revision20261203
