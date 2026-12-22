import DiffusionLower.Revision20261203.PreprocessingProductFamilyKernels
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Put per-real-input guarantees back into a true conditional
hard-family experiment. A family rule never gives a sampler its book,
its generating label, or the proof's latent observation variables. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4400000

variable {d da N : ℕ} {esc C α : ℝ} {B Ω Λ S : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]

private theorem productFamily_compProd_fresh_budget {B U V : Type*}
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B U) [IsMarkovKernel K]
    (fresh : Measure V) [IsProbabilityMeasure fresh]
    (g : (B × U) × V → ℝ≥0∞) (hg : Measurable g) {q : ℝ≥0∞}
    (hP : ∀ᵐ b ∂μ, (∫⁻ x : U × V, g ((b,x.1),x.2) ∂(K b).prod fresh)≤q) :
    (∫⁻ x, g x ∂(μ ⊗ₘ K).prod fresh)≤q := by
  rw [lintegral_prod _ hg.aemeasurable]
  let f : B × U → ℝ≥0∞ := fun x => ∫⁻ y, g (x,y) ∂fresh
  have hf : Measurable f := Measurable.lintegral_prod_right' hg
  change (∫⁻ x, f x ∂μ ⊗ₘ K)≤q
  rw [Measure.lintegral_compProd hf]
  have hBound : ∀ᵐ b ∂μ, (∫⁻ x, f (b,x) ∂K b)≤q := by
    filter_upwards [hP] with b H
    let gb : U × V → ℝ≥0∞ := fun x => g ((b,x.1),x.2)
    have hgb : Measurable gb := hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [lintegral_prod _ hgb.aemeasurable] at H
    exact H
  exact (lintegral_mono_ae hBound).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

private theorem productFamily_tv_congr {d : ℕ} (P Q P' Q' : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : P=P') (hQ : Q=Q') : totalVariationDistance P Q=totalVariationDistance P' Q' := by
  subst P'; subst Q'
  rfl

structure OriginalPaddedWitnessGuarantees (d da : ℕ) (esc C : ℝ)
    (well : OriginalPaddableUnitInput d da esc → Prop)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (off : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (α : ℝ) (P q : ℝ≥0∞) : Prop where
  offline_bound : ∀ I, I∈originalPaddableUnitClass d da esc C → well I →
    (∫⁻ x, A.queryCount I.positiveOracle x ∂originalTrainingLaw kind 1 I.prior off)≤P
  fresh_bound : ∀ I, I∈originalPaddableUnitClass d da esc C → well I →
    (∫⁻ x, originalFreshCost A F I.positiveOracle x
      ∂(originalTrainingLaw kind 1 I.prior off).prod fresh)≤q
  loss_bound : ∀ I, I∈originalPaddableUnitClass d da esc C → well I →
    (∫ x, I.conditionalTV A F fresh x ∂originalTrainingLaw kind 1 I.prior off)≤α

theorem OriginalPaddableUnitGuarantees.forAnyWitness
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (off : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure fresh] (P q : ℝ≥0∞)
    (HG : OriginalPaddableUnitGuarantees d da esc C A F kind off fresh α P q)
    (well : OriginalPaddableUnitInput d da esc → Prop) :
    OriginalPaddedWitnessGuarantees d da esc C well A F kind off fresh α P q :=
  ⟨fun _ h _ => HG.offline_bound _ h,fun _ h _ => HG.fresh_bound _ h,
    fun _ h _ => HG.loss_bound _ h⟩

theorem productFamily_average_from_real_padded_instances
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (off : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure off] [IsProbabilityMeasure fresh]
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B (PairData d N × Ω)) [IsMarkovKernel K]
    (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (oracle : B → ProductPositiveQuery d → Euc d)
    (hOracle : Measurable (fun x : B × ProductPositiveQuery d => oracle x.1 x.2))
    (hK : ∀ b, K b=originalTrainingLaw kind 1 (prior b) off)
    (well : OriginalPaddableUnitInput d da esc → Prop)
    (hAdmit : ∀ᵐ b ∂μ, ∃ I : OriginalPaddableUnitInput d da esc,
      I∈originalPaddableUnitClass d da esc C ∧ well I ∧ I.prior=prior b ∧
      I.positiveOracle=oracle b ∘ positiveQueryProduct d)
    (P q : ℝ≥0∞)
    (HG : OriginalPaddedWitnessGuarantees d da esc C well A F kind off fresh α P q) :
    let ν := μ ⊗ₘ K
    let offCost := productFamilyOffCost A oracle
    let onCost := productFamilyFreshCost A F oracle
    let tv := productFamilyTV A F oracle hOracle prior fresh
    (∫⁻ x, offCost x ∂ν)≤P ∧
      (∫⁻ x, onCost x ∂ν.prod fresh)≤q ∧
      Integrable tv ν ∧ (∫ x, tv x ∂ν)≤α := by
  intro ν offCost onCost tv
  let U := PairData d N × Ω
  have hTV : Integrable tv ν := productFamilyTV_integrable A F oracle hOracle prior fresh ν
  have hWeight :
      ∀ᵐ b ∂μ,
        (∫⁻ x : U, offCost (b,x) ∂K b)≤P ∧
        (∫⁻ x : U × Λ, onCost ((b,x.1),x.2) ∂(K b).prod fresh)≤q ∧
        (∫ x : U, tv (b,x) ∂K b)≤α := by
    filter_upwards [hAdmit] with b ⟨I,hI,hWell,hPrior,hFo⟩
    have hk : K b=originalTrainingLaw kind 1 I.prior off := by rw [hK,hPrior]
    have hOff (x : U) : offCost (b,x)=A.queryCount I.positiveOracle x := by
      rw [hFo]
      rfl
    have hOn (x : U × Λ) : onCost ((b,x.1),x.2)=originalFreshCost A F I.positiveOracle x := by
      rw [hFo]
      rfl
    have hLoss (x : U) : tv (b,x)=I.conditionalTV A F fresh x := by
      let T := productFamilyTarget (N:=N) (Ω:=Ω) prior
      let Q := productFamilyOutput A F oracle hOracle fresh
      let R := I.conditionalOutputKernel A F fresh
      have ht : T (b,x)=smoothed I.prior 1 := by rw [show T (b,x)=smoothed (prior b) 1 from productFamilyTarget_apply _ _,hPrior]
      have hq : Q (b,x)=R x := by
        change fresh.map (fun l => productFamilyFreshOut A F oracle ((b,x),l))=
          ambientConditionalOutput A F fresh I.field x
        unfold ambientConditionalOutput
        congr 1
        funext l
        change F.result (oracle b ∘ positiveQueryProduct d) ((x.1,A.result (oracle b ∘ positiveQueryProduct d) x),l)=
          F.result I.positiveOracle ((x.1,A.result I.positiveOracle x),l)
        rw [hFo]
      let _ : IsProbabilityMeasure (smoothed I.prior 1) := isProbabilityMeasure_smoothed _ _
      exact productFamily_tv_congr (T (b,x)) (Q (b,x)) (smoothed I.prior 1) (R x) ht hq
    refine ⟨?_,?_,?_⟩
    · simp_rw [hOff,hk]
      exact HG.offline_bound I hI hWell
    · simp_rw [hOn,hk]
      exact HG.fresh_bound I hI hWell
    · simp_rw [hLoss,hk]
      exact HG.loss_bound I hI hWell
  have ho : Measurable offCost := productFamilyOffCost_measurable A oracle hOracle
  have hn : Measurable onCost := productFamilyFreshCost_measurable A F oracle hOracle
  refine ⟨?_,productFamily_compProd_fresh_budget μ K fresh onCost hn
    (hWeight.mono (fun _ h => h.2.1)),hTV,?_⟩
  · change (∫⁻ p, offCost p ∂μ ⊗ₘ K)≤P
    rw [Measure.lintegral_compProd ho]
    exact (lintegral_mono_ae (hWeight.mono (fun _ h => h.1))).trans_eq (by simp)
  · change (∫ p, tv p ∂μ ⊗ₘ K)≤α
    rw [Measure.integral_compProd hTV]
    have hInner := (Measure.integrable_compProd_iff hTV.aestronglyMeasurable).1 hTV
    have hNorm (x : ProductFamilyHistory d N B Ω) : ‖tv x‖=tv x := by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact totalVariationDistance_nonneg _ _
    have hi : Integrable (fun b => ∫ x, tv (b,x) ∂K b) μ := by
      simpa only [hNorm] using hInner.2
    exact (integral_mono_ae hi (integrable_const α) (hWeight.mono (fun _ h => h.2.2))).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])

end
end DiffusionLower.Revision20261203
