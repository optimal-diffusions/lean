import DiffusionLower.Revision20261203.PreprocessingAdaptiveSmallBall
import DiffusionLower.Revision20261203.PreprocessingFiniteDecoding
import DiffusionLower.Revision20261203.PreprocessingNearestDecoder
import DiffusionLower.Revision20261203.PreprocessingTrainingRows
import Mathlib.Probability.Kernel.Basic

/-! The expected conditional TV floor for the actual signed terminal
family, given any algorithm compiled into at most M/4 adaptive linear
measurements. The output here is an arbitrary probability kernel of the
saved transcript, with independent online randomness integrated out. -/

open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S] {M d n : ℕ}
local notation "Stage" => GaussianStage S M n

def gaussianStageLegal (B : ℝ) : Set (Stage × Euc M) :=
  Prod.snd ⁻¹' gaussianCoordinateBox B

def gaussianStageConditioned (A : AdaptiveLinearProgram S M) (ν : Measure S)
    (n : ℕ) (B : ℝ) : Measure (GaussianStage S M n × Euc M) :=
  let U := A.stageObservedLaw ν n
  let F := gaussianStageLegal B
  (U F)⁻¹ • U.restrict F

theorem gaussianStageConditioned_probability (A : AdaptiveLinearProgram S M)
    (ν : Measure S) [IsProbabilityMeasure ν] (B : ℝ)
    (hB : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B)) :
    IsProbabilityMeasure (gaussianStageConditioned A ν n B) := by
  let F : Set (Stage × Euc M) := gaussianStageLegal B
  let U := A.stageObservedLaw ν n
  have hF : U F=(stdGaussian (Euc M)) (gaussianCoordinateBox B) := by
    change U (Prod.snd ⁻¹' gaussianCoordinateBox B)=_
    rw [← Measure.map_apply measurable_snd (gaussianCoordinateBox_measurable B),
      A.original_latent_marginal ν n]
  have hp : U F ≠ 0 := ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (hF.symm ▸ hB)).ne'
  have htop : U F ≠ ∞ := hF ▸ measure_ne_top _ _
  constructor
  change ((U F)⁻¹ • U.restrict F) univ=1
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hp htop]

def stageDecodedEstimator (B : ℝ) (decode : Euc d → Fin M × Bool)
    (K : Kernel Stage (Euc d)) (s : Stage) : Euc M :=
  WithLp.toLp 2 (signedPairEstimate B ((K.map decode) s))

theorem stageDecodedEstimator_measurable (B : ℝ) (decode : Euc d → Fin M × Bool)
    (K : Kernel Stage (Euc d)) : Measurable (stageDecodedEstimator B decode K) := by
  unfold stageDecodedEstimator
  apply (WithLp.measurable_toLp 2 (Fin M → ℝ)).comp
  apply Measurable.of_eval
  intro i
  unfold signedPairEstimate
  apply Measurable.const_mul
  exact (ENNReal.measurable_toReal.comp ((K.map decode).measurable_coe (measurableSet_singleton _))).sub
    (ENNReal.measurable_toReal.comp ((K.map decode).measurable_coe (measurableSet_singleton _)))

/-- Per-transcript TV controls signed latent reconstruction for the
literal original smoothed prior. -/
theorem signedPair_terminal_reconstruction (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i -
      signedLabeledCenter zPlus zMinus j‖^2)
    (Q : Measure (Euc d)) [IsProbabilityMeasure Q] :
    let P := signedPairPrior zPlus zMinus B u.ofLp
    let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
    let _ := isProbabilityMeasure_smoothed P δ
    let decode := nearestDecoder (signedLabeledCenter zPlus zMinus) j₀
    (∑ i, |u i - signedPairEstimate B (Q.map decode) i|)/(2*B*M) ≤
      totalVariationDistance (smoothed P δ) Q+(2*M:ℝ)*Real.exp (-(d:ℝ)/8) := by
  intro P _ _ decode
  let L := signedTrainingLaw B u
  let _ := signedTrainingLaw_probability hM B u
  let z := signedLabeledCenter zPlus zMinus
  let hD := nearestDecoder_measurable z j₀
  have hLP : L.map z=P := signedTrainingLaw_physical hM hB u hu zPlus zMinus
  have hMass := signedTrainingLaw_singleton hM hB u hu
  let _ := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2
    (isProbabilityMeasure_smoothed P δ)
  have hT (R : Measure (Euc d)) [IsProbabilityMeasure R] (hR : R=P) :
      let _ := isProbabilityMeasure_smoothed R δ
      let _ := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2
        (isProbabilityMeasure_smoothed R δ)
      totalVariationDistance L ((smoothed R δ).map decode) =
        totalVariationDistance L ((smoothed P δ).map decode) := by
    subst R
    rfl
  have hErr := nearestDecoder_terminal_totalVariation L z j₀ hδ hSep
  have hErr' : totalVariationDistance L ((smoothed P δ).map decode) ≤
      (2*M:ℝ)*Real.exp (-(d:ℝ)/8) := by
    have h := hErr.trans_eq (show (Fintype.card (Fin M × Bool):ℝ)*Real.exp (-(d:ℝ)/8) =
        (2*M:ℝ)*Real.exp (-(d:ℝ)/8) by simp [Fintype.card_prod,mul_comm])
    exact (hT _ hLP).symm ▸ h
  exact signedPair_reconstruction_from_terminal_TV hM hB u.ofLp (smoothed P δ) Q decode hD L hMass hErr'

def signedFamilyConditionalTV (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (zPlus zMinus : Fin M → Euc d) (δ : ℝ) (K : Kernel Stage (Euc d)) [IsMarkovKernel K]
    (p : Stage × Euc M) : ℝ≥0∞ := by
  classical
  exact if h : ∀ i, |p.2 i| ≤ B then
    let _ := signedPair_probability hM zPlus zMinus hB p.2.ofLp h
    let _ := isProbabilityMeasure_smoothed (signedPairPrior zPlus zMinus B p.2.ofLp) δ
    ENNReal.ofReal (totalVariationDistance (smoothed (signedPairPrior zPlus zMinus B p.2.ofLp) δ) (K p.1))
  else 0

/-- There is an actual absolute floor for every output kernel of the
capped linear transcript, before debiting the original online calls. -/
theorem signedFamily_capped_conditional_TV_floor (hM : 0 < M) (hCap : 4*n ≤ M)
    (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 < B)
    (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i -
      signedLabeledCenter zPlus zMinus j‖^2)
    (K : Kernel Stage (Euc d)) [IsMarkovKernel K] :
    ENNReal.ofReal (1/(128*B) - (2*M:ℝ)*Real.exp (-(d:ℝ)/8)) *
      (1-ENNReal.ofReal (Real.exp (-(M:ℝ)/32))) ≤
        ∫⁻ p, signedFamilyConditionalTV hM hB zPlus zMinus δ K p ∂gaussianStageConditioned A ν n B := by
  classical
  let μ := gaussianStageConditioned A ν n B
  let _ := gaussianStageConditioned_probability (n:=n) A ν B hBox
  let D := nearestDecoder (signedLabeledCenter zPlus zMinus) j₀
  let a := stageDecodedEstimator B D K
  let f := signedFamilyConditionalTV hM hB zPlus zMinus δ K
  let E := smallReconstructionEvent a
  let c := ENNReal.ofReal (1/(128*B)-(2*M:ℝ)*Real.exp (-(d:ℝ)/8))
  have hE : MeasurableSet E := smallReconstructionEvent_measurable (stageDecodedEstimator_measurable B D K)
  have hSmall : μ E ≤ ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) :=
    adaptive_linear_small_reconstruction_conditioned hM hCap A ν a
      (stageDecodedEstimator_measurable B D K) hBox
  have hLegal : ∀ᵐ p ∂μ, ∀ i, |p.2 i| ≤ B := by
    apply Measure.ae_smul_measure
    exact ae_restrict_mem ((gaussianCoordinateBox_measurable B).preimage measurable_snd)
  have hOn : ∀ᵐ p ∂μ, Eᶜ.indicator (fun _ => c) p ≤ f p := by
    filter_upwards [hLegal] with p hp
    by_cases h : p∈Eᶜ
    · rw [indicator_of_mem h]
      have hLarge : (M:ℝ)/64 < ∑ i, |p.2 i-a p.1 i| := lt_of_not_ge h
      let P := signedPairPrior zPlus zMinus B p.2.ofLp
      let _ := signedPair_probability hM zPlus zMinus hB p.2.ofLp hp
      let _ := isProbabilityMeasure_smoothed P δ
      let _ : IsProbabilityMeasure (K p.1) := inferInstance
      have hDecode := signedPair_terminal_reconstruction hM hB p.2 hp zPlus zMinus j₀ hδ hSep (K p.1)
      change (M:ℝ)/64 < ∑ i, |p.2 i-signedPairEstimate B ((K.map D) p.1) i| at hLarge
      rw [Kernel.map_apply _ (nearestDecoder_measurable _ _)] at hLarge
      have hb : 0 < (2*B*M:ℝ) := mul_pos (mul_pos (by norm_num) hB) (Nat.cast_pos.mpr hM)
      have hC : (M:ℝ)/64/(2*B*M) = 1/(128*B) := by field_simp; ring
      have H := ((div_lt_div_iff_of_pos_right hb).2 hLarge).le.trans hDecode
      rw [hC] at H
      change c ≤ signedFamilyConditionalTV hM hB zPlus zMinus δ K p
      rw [signedFamilyConditionalTV,dite_eq_left hp]
      exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.2 H)
    · rw [indicator_of_notMem h]
      exact zero_le
  calc
    _ ≤ c*μ Eᶜ := by
      rw [measure_compl hE (measure_ne_top _ _),measure_univ]
      exact mul_le_mul' le_rfl (tsub_le_tsub_left hSmall 1)
    _ = ∫⁻ p, Eᶜ.indicator (fun _ => c) p ∂μ := by rw [lintegral_indicator hE.compl,setLIntegral_const]
    _ ≤ _ := lintegral_mono_ae hOn

end
end DiffusionLower.Revision20261203
