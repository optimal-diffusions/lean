import SqrtDiffusion.CurrentMatching.IntrinsicPromises
import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingGuarantees

/-! Padding transports the actual original preprocessing laws and true
counts individually, preserving arbitrary current input subclasses. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactPadding
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript RevisedPadding
variable {m p N : ℕ} {esc : ℝ} {Ω Λ T : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

def asPaddable (I : Input m m 1 esc) : OriginalPaddableUnitInput m (m+p) esc where
  prior := I.prior
  field := I.field
  probability := inferInstance
  moment := I.prior_ok.second_moment.trans (by exact_mod_cast (Nat.le_add_right m p))
  field_ok := I.field_ok

theorem pad_eq (hm : 0<m) (I : Input m m 1 esc) (hI : fitsBall I) :
    originalPadUnitInput (p:=p) hm (asPaddable (p:=p) I) =
      paddedInput (originalPadDim m p) hm zero_lt_one le_rfl (by exact_mod_cast (show 1≤m+p by omega))
        (by exact_mod_cast (Nat.le_add_right m p)) I hI := by rfl

theorem pad_allTimeBoth (hm : 0<m) (I : Input m m 1 esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1≤C) (h : I∈allTimeBothScoresClass m m 1 esc C) :
    originalPadUnitInput (p:=p) hm (asPaddable (p:=p) I) ∈ allTimeBothScoresClass (m+p) ((m+p:ℕ):ℝ) 1 esc C := by
  rw [pad_eq hm I hI]
  exact paddedInput_allTimeBoth (originalPadDim m p) hm zero_lt_one le_rfl
    (by exact_mod_cast (show 1≤m+p by omega)) (by exact_mod_cast (Nat.le_add_right m p)) le_rfl I hI hC h

theorem measurable_originalFreshCost {d : ℕ} (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
    (f : PositiveQuery d → Euc d) (hf : Measurable f) : Measurable (originalFreshCost A F f) := by
  classical
  have hc : Measurable (F.queryCount f) := by
    apply Measurable.tsum
    intro i
    exact Measurable.ite (F.measurableSet_active' hf i) measurable_const measurable_const
  exact hc.comp ((((measurable_fst.prodMk (A.measurable_result' hf)).comp measurable_fst)).prodMk measurable_snd)

theorem fresh_cost_integral (hm : 0<m) (I : Input m m 1 esc)
    (A : OriginalPrep (m+p) N Ω T) (F : OriginalFresh (m+p) N T Λ)
    (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    (∫⁻ x, originalFreshCost (originalPadNativePrep A) (originalPadNativeFresh F) I.positiveOracle x
      ∂(originalTrainingLaw (N:=N) .clean 1 I.prior ((originalPadExtraData .clean p N).prod offline)).prod fresh) =
    (∫⁻ x, originalFreshCost A F (originalPadUnitInput hm (asPaddable (p:=p) I)).positiveOracle x
      ∂(originalTrainingLaw (N:=N) .clean 1 (originalPadUnitInput hm (asPaddable (p:=p) I)).prior offline).prod fresh) := by
  let J := originalPadUnitInput hm (asPaddable (p:=p) I)
  let e := originalPadPrepObserve (m:=m) (p:=p) (N:=N) (Ω:=Ω)
  let E := Prod.map e (id : Λ → Λ)
  have he : Measurable e := originalPadPrepObserve_measurable
  have hE : Measurable E := he.prodMap measurable_id
  have hlaw := originalPad_full_observation_law (p:=p) (N:=N) I.prior .clean offline
  have hlaw' : ((originalTrainingLaw (N:=N) .clean 1 I.prior ((originalPadExtraData .clean p N).prod offline)).prod fresh).map E =
      (originalTrainingLaw (N:=N) .clean 1 J.prior offline).prod fresh := by
    rw [← Measure.map_prod_map _ _ he measurable_id,Measure.map_id,hlaw]
    rfl
  have heq (x : (PairData m N × (PairData p N × Ω)) × Λ) :
      originalFreshCost (originalPadNativePrep A) (originalPadNativeFresh F) I.positiveOracle x =
        originalFreshCost A F J.positiveOracle (E x) :=
    (originalPad_counts_and_output hm (asPaddable (p:=p) I) A F x.1 x.2).2.2.1
  simp_rw [heq]
  rw [← lintegral_map (measurable_originalFreshCost A F J.positiveOracle J.measurable_positiveOracle) hE,hlaw']

theorem conditional_TV_integral_le (hm : 0<m) (I : Input m m 1 esc)
    (A : OriginalPrep (m+p) N Ω T) (F : OriginalFresh (m+p) N T Λ)
    (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    (∫ x, ambientConditionalLoss false (originalPadNativePrep A) (originalPadNativeFresh F) fresh I x
      ∂originalTrainingLaw (N:=N) .clean 1 I.prior ((originalPadExtraData .clean p N).prod offline)) ≤
    (∫ x, ambientConditionalLoss false A F fresh (originalPadUnitInput hm (asPaddable (p:=p) I)) x
      ∂originalTrainingLaw (N:=N) .clean 1 (originalPadUnitInput hm (asPaddable (p:=p) I)).prior offline) := by
  let J := originalPadUnitInput hm (asPaddable (p:=p) I)
  let μ := originalTrainingLaw (N:=N) .clean 1 I.prior ((originalPadExtraData .clean p N).prod offline)
  let ν := originalTrainingLaw (N:=N) .clean 1 J.prior offline
  let e := originalPadPrepObserve (m:=m) (p:=p) (N:=N) (Ω:=Ω)
  let f := ambientConditionalLoss false A F fresh J
  have he : Measurable e := originalPadPrepObserve_measurable
  have hlaw : μ.map e=ν := originalPad_full_observation_law I.prior .clean offline
  have hf : Integrable f ν := ambientConditionalLoss_integrable false A F fresh J ν
  have hfm : AEStronglyMeasurable f (μ.map e) := hlaw.symm ▸ hf.aestronglyMeasurable
  have hfi : Integrable (f ∘ e) μ := (integrable_map_measure hfm he.aemeasurable).1 (hlaw.symm ▸ hf)
  have hi := ambientConditionalLoss_integrable false (originalPadNativePrep A) (originalPadNativeFresh F) fresh I μ
  apply (integral_mono hi hfi (fun x => originalPadConditionalTV_le hm (asPaddable (p:=p) I) A F fresh x)).trans
  change (∫ x, f (e x) ∂μ) ≤ ∫ x, f x ∂ν
  rw [← integral_map he.aemeasurable hfm,hlaw]

end SqrtDiffusion.CurrentMatching.ExactPadding
