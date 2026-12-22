import DiffusionLower.Revision20261203.PreprocessingConditionalFreshAverage
import DiffusionLower.Revision20261203.PreprocessingLabeledPhysicalOracle
import DiffusionLower.Revision20261203.PreprocessingLabeledActualAdaptive
import DiffusionLower.Revision20261203.PreprocessingJointExposure

/-! True book/data/seed averaging for the conditional fresh oracle cost
in (3.17). The target of the conditional law is the actual saved state.
The count is the count of the true fresh run, and the hidden simulator
does not give the sampler the latent labels. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4500000

variable {I Ω Λ S : Type*} [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]
variable {r m M N : ℕ}

abbrev DenseBookArray (I : Type*) (m M : ℕ) := I → Dense.Revised.Book m M
abbrev DenseLatentTraining (I : Type*) (r m M N : ℕ) := Fin N → denseTrainingRowSeed I r m M

theorem actualDenseDataset_joint_measurable (c : I → Euc r) (t : Fin N → ℝ) :
    Measurable (fun p : DenseBookArray I m M × DenseLatentTraining I r m M N =>
      actualDenseDataset c t p.2 p.1) := by
  apply Measurable.of_eval
  intro i
  let F : DenseBookArray I m M × DenseLatentTraining I r m M N →
      DenseBookArray I m M × denseTrainingRowSeed I r m M :=
    fun p => (p.1,p.2 i)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let g : DenseBookArray I m M × denseTrainingRowSeed I r m M → Euc (r+m) :=
    fun p => labeledTrainingOutputRow c p.1 (t i) p.2
  have hg : Measurable g := labeledTrainingOutputRow_joint_measurable c (t i)
  change Measurable (g ∘ F)
  exact hg.comp hF

variable [DecidableEq I] [Nonempty I]

theorem actual_labeled_average_conditional_hit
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
    (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0) :
    let E := Dense.Revised.budget m A₀ β K
    let P := Measure.pi (fun _ : I =>
      retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b))
    let σ := (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).prod offline
    let oracle := denseMaskedBorel Finset.univ c T β K E ψ ζ
    let H := DenseBookArray I m M × (DenseLatentTraining I r m M N × Ω)
    let data := fun p : H => actualDenseDataset c time p.2.1 p.1
    let pick := fun q : Query (r+m) => denseLabelSelected c T (physicalBlockSplit r m q.2).1
    let expose := fun p : H => exposedThroughOffline A (fun i => (p.2.1 i).1.1)
      p.2.2 (data p) (oracle p.1) pick
    let seed := fun p : H => (data p,A.result (oracle p.1) (data p,p.2.2))
    let Q := fun p : H => fresh.map (fun l => F.result (oracle p.1) (seed p,l))
    let count := fun p : H × Λ => F.queryCount (oracle p.1.1) (seed p.1,p.2)
    (∫⁻ p, Q p (denseUnseenTest c p.1 (Finset.univ \ expose p)) ∂(P.prod σ)) ≤
      6*ENNReal.ofReal (6/K)*(∫⁻ p, count p ∂((P.prod σ).prod fresh))+
        ENNReal.ofReal (4*Real.exp (-(Cloud.Revised.falseHitRate-k)*m)) := by
  classical
  intro E P σ oracle H data pick expose seed Q count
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
  change (∫⁻ p, (fresh.map (fun l => out (p,l))) (test p) ∂(P.prod σ))≤_
  apply true_conditional_average_from_fixed_seeds P σ fresh out hout test hTest count hcount
  intro w
  exact dense_actual_fresh_recognition_after_offline A F w.1.1 time w.1.2 w.2 c hm hM
    hb hb' hK hA₀ hA hSize hCard hMass ψ ζ hψ hζ hψ0

end
end DiffusionLower.Revision20261203
