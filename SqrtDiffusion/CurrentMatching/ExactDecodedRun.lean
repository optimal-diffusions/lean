import SqrtDiffusion.CurrentMatching.ExactNativeOracle
import SqrtDiffusion.CurrentMatching.ExactNativeSuppression

/-! The finite decoded risk along the actual compiled run is bounded by
the physical zero-query conditional risk under the original clean data law. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
private theorem tv_congr {X : Type*} [MeasurableSpace X]
    (P Q P' Q' : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hP : P=P') (hQ : Q=Q') :
    totalVariationDistance P Q = totalVariationDistance P' Q' := by
  subst P'
  subst Q'
  rfl

variable {M n J N : ℕ} [NeZero M] [NeZero J]
  {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

theorem integral_decoded_run_le {B R δ : ℝ} (hB : 0<B) (hδ : 0<δ)
    (u : Euc M) (hu : ∀ i, |u i|≤B) (zPlus zMinus : Fin M → Euc n)
    (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤R^2) (j₀ : Fin M × Bool)
    (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (hExact : ∀ s, A.haltTime (oracle (J:=J) zPlus zMinus B u) s = N) :
    let steps := twoPhase A zPlus zMinus B
    let L := scalarScheduleProgram steps
    let K := (stageZeroKernel (M:=M) (ℓ:=steps.length) A F fresh).map (decode zPlus zMinus j₀ J)
    let _ := Kernel.IsMarkovKernel.map (stageZeroKernel (M:=M) (ℓ:=steps.length) A F fresh) (measurable_decode zPlus zMinus j₀ J)
    let _ := signedPair_probability (NeZero.pos M) zPlus zMinus hB u.ofLp hu
    let _ := isProbabilityMeasure_smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ
    (∫ s, totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u)
      (K (L.runStage s u steps.length)) ∂scalarSeedLaw offline) ≤
    ∫ p, totalVariationDistance (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ)
      (nativeZeroKernel A F (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u) fresh p)
      ∂(trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod offline := by
  intro steps L K _ _ _
  let P := signedPairPrior zPlus zMinus B u.ofLp
  let target := smoothed (prior P J) δ
  let Z := nativeZeroKernel A F (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u) fresh
  let K0 := stageZeroKernel (M:=M) (ℓ:=steps.length) A F fresh
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map K0 (measurable_decode zPlus zMinus j₀ J)
  have hg : Measurable (fun s => totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u) (K s)) :=
    measurable_conditional_TV_kernel (Kernel.const _ (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u)) K
  have hz : Measurable (fun p => totalVariationDistance target (Z p)) :=
    measurable_conditional_TV_kernel (Kernel.const _ target) Z
  have hrun : Measurable (fun s : FullState M n J N Ω => L.runStage s u steps.length) :=
    (L.measurable_runStage steps.length).comp (measurable_id.prodMk measurable_const)
  have hleft : Integrable (fun ω : CollectorSeed M n J N Ω =>
      totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u)
        (K (L.runStage (initialState ω) u steps.length))) (collectorSeedLaw offline) :=
    Integrable.of_bound (hg.comp (hrun.comp measurable_initialState)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (totalVariationDistance_nonneg _ _)]; exact totalVariationDistance_le_one _ _)
  have hright : Integrable (fun ω : CollectorSeed M n J N Ω => totalVariationDistance target
      (Z (observedSeed zPlus zMinus B u ω))) (collectorSeedLaw offline) :=
    Integrable.of_bound (hz.comp (measurable_observedSeed zPlus zMinus B u)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (totalVariationDistance_nonneg _ _)]; exact totalVariationDistance_le_one _ _)
  change (∫ s, totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u)
    (K (L.runStage s u steps.length)) ∂(collectorSeedLaw offline).map initialState) ≤ _
  erw [integral_map measurable_initialState.aemeasurable (hg.comp hrun).aestronglyMeasurable,
    ← observedSeed_law hB u hu zPlus zMinus offline,
    integral_map (measurable_observedSeed zPlus zMinus B u).aemeasurable hz.aestronglyMeasurable]
  apply integral_mono hleft hright
  intro ω
  have hk := stageZeroKernel_at_actual_run hB u hu zPlus zMinus hZ A F fresh
    (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u)
    (oracle_actual (NeZero.pos M) hB u hu zPlus zMinus hZ) hExact ω
  have hmap : K (L.runStage (initialState ω) u steps.length) =
      (Z (observedSeed zPlus zMinus B u ω)).map (decode zPlus zMinus j₀ J) := by
    rw [Kernel.map_apply _ (measurable_decode zPlus zMinus j₀ J),hk,← nativeZeroKernel_apply]
  have ht : ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u = target.map (decode zPlus zMinus j₀ J) := by
    rw [ExactSigned.repeatedKernel_apply,decoded_target_law (NeZero.pos M) hB u hu zPlus zMinus j₀ J hδ]
  change totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J u)
    (K (L.runStage (initialState ω) u steps.length)) ≤
    totalVariationDistance target (Z (observedSeed zPlus zMinus B u ω))
  let : IsProbabilityMeasure (target.map (decode zPlus zMinus j₀ J)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_decode zPlus zMinus j₀ J).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ((Z (observedSeed zPlus zMinus B u ω)).map (decode zPlus zMinus j₀ J)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_decode zPlus zMinus j₀ J).aemeasurable).2 inferInstance
  have hTV := tv_congr _ _ _ _ ht hmap
  exact hTV.le.trans (totalVariationDistance_map_le target (Z (observedSeed zPlus zMinus B u ω))
    (decode zPlus zMinus j₀ J) (measurable_decode zPlus zMinus j₀ J))

end SqrtDiffusion.CurrentMatching.ExactProduct
