import DiffusionLower.Revision20261203.PreprocessingLabeledConditionalFresh
import DiffusionLower.Revision20261203.PreprocessingLabeledTargetCalibration
import DiffusionLower.Revision20261203.PreprocessingLabeledTestLaws
import DiffusionLower.Revision20261203.PreprocessingRecognitionMetrics
import DiffusionLower.Revision20261203.PreprocessingExposureBudget

/-! Finite quantitative moderate-case lower bound for actual arbitrary
preprocessing and fresh sampling, under either manuscript metric. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3600000

variable {I Ω Λ S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]
variable {r m M N : ℕ}

theorem actual_labeled_moderate_conditional_fresh_lower
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (Query (r+m)) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (Query (r+m)) (Euc (r+m)) (Euc (r+m)))
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ) (c : I → Euc r) (hm : 0<m) (hM : 1≤M)
    {β K A₀ T b k : ℝ} (hb : 0<β) (hb' : β≤1/2) (hK : 1≤K) (hA₀ : 0<A₀)
    (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2≤A₀)
    (hSize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2≤A₀^2*β^2*(2:ℝ)^M)
    (hCard : (Fintype.card (Dense.WordIndex M):ℝ)≤Real.exp (k*m))
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    {a : ℝ} (ha : 0<a) (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hLabel : (Fintype.card I:ℝ)*Real.exp (-a/32)≤1/4)
    (hPayload : Real.exp (-(m:ℝ)/20)≤1/4)
    (hBlind : 4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)≤β/16)
    {Poff : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+Poff≤(Fintype.card I:ℝ≥0∞)/4) :
    let ψ := concreteLabeledSpatialGate
    let ζ := concreteLabeledTimeGate T
    let E := Dense.Revised.budget m A₀ β K
    let P := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let σ := (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).prod offline
    let oracle := denseMaskedBorel Finset.univ c T β K E ψ ζ
    let H := DenseBookArray I m M × (DenseLatentTraining I r m M N × Ω)
    let data := fun p : H => actualDenseDataset c time p.2.1 p.1
    let pick := fun q : Query (r+m) => denseLabelSelected c T (physicalBlockSplit r m q.2).1
    let _expose := fun p : H => exposedThroughOffline A (fun i => (p.2.1 i).1.1)
      p.2.2 (data p) (oracle p.1) pick
    let seed := fun p : H => (data p,A.result (oracle p.1) (data p,p.2.2))
    let Q := fun p : H => fresh.map (fun l => F.result (oracle p.1) (seed p,l))
    let count := fun p : H × Λ => F.queryCount (oracle p.1.1) (seed p.1,p.2)
    let offCount := fun p : H => A.queryCount (oracle p.1) (data p,p.2.2)
    let π := fun p : H => smoothed (ambientLabeledDensePrior c p.1 β) 1
    let hπ : ∀ p : H, IsProbabilityMeasure (π p) := fun p => by
      let μ := ambientLabeledDensePrior c p.1 β
      let _ : IsProbabilityMeasure μ := ambientLabeledPrior_probability c
        (fun i => Dense.Revised.prior (p.1 i) β)
        (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM _ hb.le (by linarith))
      exact isProbabilityMeasure_smoothed μ 1
    let hQ : ∀ p : H, IsProbabilityMeasure (Q p) := fun p => by
      have hO : Measurable (fun z : DenseBookArray I m M × Query (r+m) => oracle z.1 z.2) :=
        denseMaskedBorel_joint hm hM _ c T hb.le hb' K E ψ ζ
          concreteLabeledSpatialGate_smooth.continuous.measurable
          (concreteLabeledTimeGate_smooth T).continuous.measurable
      have hp : Measurable (oracle p.1) := hO.comp measurable_prodMk_left
      have hs : Measurable (fun l : Λ => (seed p,l)) := measurable_const.prodMk measurable_id
      have hf : Measurable (fun l : Λ => F.result (oracle p.1) (seed p,l)) :=
        (F.measurable_result' hp).comp hs
      exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    let TV := fun p : H => @totalVariationDistance (Euc (r+m)) _ (π p) (Q p) (hπ p) (hQ p)
    let Hell := fun p : H => Real.sqrt
      (@squaredHellinger (Euc (r+m)) _ (π p) (Q p) (hπ p) (hQ p))
    let ν := P.prod σ
    (∫⁻ p, offCount p ∂ν)≤Poff →
    ((Integrable TV ν ∧ (∫ p, TV p ∂ν)≤β/8) ∨
      (Integrable Hell ν ∧ (∫ p, Hell p ∂ν)≤Real.sqrt (β/2)/4)) →
    ENNReal.ofReal (β*K/576) ≤ ∫⁻ p, count p ∂(ν.prod fresh) := by
  classical
  intro ψ ζ E P σ oracle H data pick expose seed Q count offCount π hπ hQ TV Hell ν hOffline hRisk
  have hψ : Measurable ψ := concreteLabeledSpatialGate_smooth.continuous.measurable
  have hζ : Measurable ζ := (concreteLabeledTimeGate_smooth T).continuous.measurable
  have hψ0 (w : ℝ) (hw : w≤1/2) : ψ w=0 := concreteLabeledSpatialGate_zero hw
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ := retainedBookLaw_probability
    (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw I) := labeledTrainingIndexLaw_probability
  have hBook : Nonempty (Dense.Revised.Book m M) :=
    nonempty_of_isProbabilityMeasure (Dense.Revised.bookLaw m M)
  let _ := denseTrainingSeedLaw_probability hm hM (Classical.choice hBook) hb.le (by linarith)
  let _ : IsProbabilityMeasure (denseTrainingRowSeedLaw I r m M β) :=
    inferInstanceAs (IsProbabilityMeasure (((labeledTrainingIndexLaw I).prod
      (denseTrainingSeedLaw m M β)).prod (stdGaussian (Euc (r+m)))))
  let _ : IsProbabilityMeasure σ := by unfold σ; infer_instance
  have hD : Measurable data := by
    let g : H → DenseBookArray I m M × DenseLatentTraining I r m M N :=
      fun p => (p.1,p.2.1)
    have hg : Measurable g := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    change Measurable ((fun p : DenseBookArray I m M × DenseLatentTraining I r m M N =>
      actualDenseDataset c time p.2 p.1) ∘ g)
    exact (actualDenseDataset_joint_measurable c time).comp hg
  have hO : Measurable (fun p : DenseBookArray I m M × Query (r+m) => oracle p.1 p.2) :=
    denseMaskedBorel_joint hm hM Finset.univ c T hb.le hb' K E ψ ζ hψ hζ
  have hHistory (J : Finset I) : MeasurableSet {p : H | expose p=J} := by
    let W := DenseLatentTraining I r m M N × Ω
    let g : W × DenseBookArray I m M → (Fin N → Euc (r+m)) := data ∘ Prod.swap
    have hg : Measurable g := hD.comp measurable_swap
    let j : W → Fin N → I := fun p i => (p.1 i).1.1
    have hj (i : Fin N) : Measurable (fun w => j w i) :=
      (measurable_fst.comp measurable_fst).comp ((measurable_pi_apply i).comp measurable_fst)
    let W0 : Set (W × DenseBookArray I m M) := {p |
      exposedThroughOffline A (j p.1) p.1.2 (g p) (oracle p.2) pick=J}
    have hM0 : MeasurableSet W0 := joint_exposed_history_cells A g hg j hj Prod.snd measurable_snd
      oracle hO pick (denseMaskedBorel_pick_fiber c T) J
    change MeasurableSet (Prod.swap ⁻¹' W0)
    exact hM0.preimage measurable_swap
  let p₀ : H → DenseBookArray I m M × ((Fin N → Euc (r+m)) × Ω) := fun p => (p.1,(data p,p.2.2))
  have hp₀ : Measurable p₀ := measurable_fst.prodMk (hD.prodMk (measurable_snd.comp measurable_snd))
  let o₀ : DenseBookArray I m M × ((Fin N → Euc (r+m)) × Ω) → S :=
    fun p => A.result (oracle p.1) p.2
  have ho₀ : Measurable o₀ := A.measurable_result hO
  have hSeed : Measurable seed := by
    change Measurable (fun p : H => (data p,o₀ (p₀ p)))
    exact hD.prodMk (ho₀.comp hp₀)
  let p₁ : H × Λ → DenseBookArray I m M × (((Fin N → Euc (r+m)) × S) × Λ) :=
    fun p => (p.1.1,(seed p.1,p.2))
  have hp₁ : Measurable p₁ := (measurable_fst.comp measurable_fst).prodMk
    ((hSeed.comp measurable_fst).prodMk measurable_snd)
  let out : H × Λ → Euc (r+m) := fun p => F.result (oracle p.1.1) (seed p.1,p.2)
  have hout : Measurable out := by
    let g := fun p : DenseBookArray I m M × (((Fin N → Euc (r+m)) × S) × Λ) => F.result (oracle p.1) p.2
    have hg : Measurable g := F.measurable_result hO
    change Measurable (g ∘ p₁)
    exact hg.comp hp₁
  have hcount : Measurable count := by
    let g := fun p : DenseBookArray I m M × (((Fin N → Euc (r+m)) × S) × Λ) =>
      F.queryCount (oracle p.1) p.2
    have hg : Measurable g := measurable_family_query_count F oracle hO
    change Measurable (g ∘ p₁)
    exact hg.comp hp₁
  let test : H → Set (Euc (r+m)) :=
    fun p => denseUnseenTest c p.1 (Finset.univ \ expose p)
  have hTest : MeasurableSet {p : H × Euc (r+m) | p.2∈test p.1} := by
    let V : Finset I → Set (DenseBookArray I m M × Euc (r+m)) :=
      fun J => {p | p.2∈denseUnseenTest c p.1 (Finset.univ \ J)}
    let G : H × Euc (r+m) → DenseBookArray I m M × Euc (r+m) := fun p => (p.1.1,p.2)
    have hG : Measurable G := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have he : {p : H × Euc (r+m) | p.2∈test p.1} =
        ⋃ J : Finset I, {p : H × Euc (r+m) | expose p.1=J} ∩ G ⁻¹' V J := by
      ext p
      simp only [test,V,G,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨expose p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro J
    have hV : MeasurableSet (V J) := denseUnseenTest_joint_measurable c _
    exact ((hHistory J).preimage measurable_fst).inter (hV.preimage hG)
  have hν : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ := hν
  have hMem (p : H) : MeasurableSet (test p) := by
    have hf : Measurable (fun x : Euc (r+m) => (p,x)) := measurable_const.prodMk measurable_id
    change MeasurableSet ((fun x : Euc (r+m) => (p,x)) ⁻¹' {z : H × Euc (r+m) | z.2∈test z.1})
    exact hTest.preimage hf
  let U : H → Finset I := fun p => Finset.univ \ expose p
  have hU (J : Finset I) : MeasurableSet {p : H | U p=J} := by
    let V := {B : Finset I | Finset.univ \ B=J}
    have he : {p : H | U p=J}=⋃ B : V, {p : H | expose p=B.val} := by
      ext p
      simp only [U,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun h => ⟨⟨expose p,h⟩,rfl⟩,fun ⟨B,h⟩ => h.symm ▸ B.property⟩
    rw [he]
    exact MeasurableSet.iUnion (fun B => hHistory B.val)
  have hOutMass : Measurable (fun p : H => Q p (test p)) := by
    change Measurable (fun p : H => (fresh.map (fun l => out (p,l))) (denseUnseenTest c p.1 (U p)))
    exact dense_test_of_measurable_output_mass fresh c Prod.fst measurable_fst U hU out hout
  have hTarMass : Measurable (fun p : H => π p (test p)) := by
    let f : Finset I → H → ℝ≥0∞ := fun J p =>
      smoothed (ambientLabeledDensePrior c p.1 β) 1 (denseUnseenTest c p.1 J)
    have hf (J : Finset I) : Measurable (f J) :=
      (dense_recognition_mass_joint_measurable c J hm hM hb.le (by linarith)).comp measurable_fst
    intro V hV
    have he : (fun p : H => π p (test p)) ⁻¹' V =
        ⋃ J : Finset I, {p : H | U p=J} ∩ (f J) ⁻¹' V := by
      ext p
      simp only [mem_preimage,mem_inter_iff,mem_iUnion,mem_ofPred_eq]
      change f (U p) p ∈ V ↔ _
      exact ⟨fun h => ⟨U p,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [he]
    exact MeasurableSet.iUnion (fun J => (hU J).inter (hf J hV))
  let portion : H → ℝ := fun p => ((expose p).card:ℝ)/Fintype.card I
  have hI : Integrable portion ν := exposure_fraction_integrable ν expose hHistory
  have h0 (p : H) : 0≤portion p := by unfold portion; positivity
  have h1 (p : H) : portion p≤1 := by
    unfold portion
    exact (div_le_one (by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›)).2
      (by exact_mod_cast Finset.card_le_univ (expose p))
  have hOCount : Measurable offCount := by
    let g := fun p : DenseBookArray I m M × ((Fin N → Euc (r+m)) × Ω) =>
      A.queryCount (oracle p.1) p.2
    have hg : Measurable g := measurable_family_query_count A oracle hO
    change Measurable (g ∘ p₀)
    exact hg.comp hp₀
  have hpBound : (∫ p, portion p ∂ν)≤1/4 :=
    average_exposed_share_from_true_offline_budget ν expose hHistory offCount hOCount
      (fun p => exposedThroughOffline_charged A _ _ _ _ _) hOffline hBudget
  have hM0 (p : H) : (β/2)*(1-portion p)≤(π p).real (test p) :=
    actual_dense_labeled_unseen_mass_real c p.1 (expose p) hm hM ha hb.le (by linarith)
      hSep hLabel hPayload
  let q := ∫⁻ p, count p ∂(ν.prod fresh)
  let blind := 4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)
  have hPay : (∫⁻ p, Q p (test p) ∂ν) ≤ 6*ENNReal.ofReal (6/K)*q+ENNReal.ofReal blind :=
    actual_labeled_average_conditional_hit A F offline fresh time c hm hM hb hb' hK hA₀
      hA hSize hCard hMass ψ ζ hψ hζ hψ0
  have hρ : 0<(6:ℝ)/K := by positivity
  have hB0 : 0≤blind := by unfold blind; positivity
  have hB1 : blind≤(β/2)/8 := by unfold blind; linarith only [hBlind]
  have hRate : ENNReal.ofReal ((β/2)/(48*(6/K)))≤q := by
    rcases hRisk with h|h
    · exact conditional_recognition_TV_paid_rate ν π Q hπ hQ test portion hMem hTarMass hOutMass hI
        (by positivity) hρ hB0 hB1 (by linarith : β/8≤(β/2)/4) h.1 h.2 hM0 hpBound hPay
    · exact conditional_recognition_first_moment_Hellinger_paid_rate ν π Q hπ hQ test portion
        hMem hTarMass hOutMass hI h0 h1 (by positivity) hρ hB0 hB1 le_rfl h.1 h.2 hM0 hpBound hPay
  have he : (β/2)/(48*(6/K))=β*K/576 := by
    field_simp [show K≠0 by positivity]
    ring
  rwa [he] at hRate

end
end DiffusionLower.Revision20261203
