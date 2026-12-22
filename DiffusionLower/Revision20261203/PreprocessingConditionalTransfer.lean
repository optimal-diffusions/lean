import DiffusionLower.Revision20261203.PreprocessingExactReconstructionTV
import DiffusionLower.Revision20261203.PreprocessingFiniteRun

/-! Turn any uniform true-instance conditional TV bound for the capped
output into the necessary quantitative inequality. Integrate a measurable
reconstruction event instead of assuming joint measurability of a
supremum over all measurable TV test events. -/

open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S] {M d n : ℕ}
local notation "Stage" => GaussianStage S M n

theorem signedFamily_uniform_capped_TV_necessary (hM : 0 < M) (hCap : 4*n ≤ M)
    (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 < B)
    (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i -
      signedLabeledCenter zPlus zMinus j‖^2)
    (K : Kernel Stage (Euc d)) [IsMarkovKernel K] {τ : ℝ≥0∞}
    (hUniform : ∀ u : Euc M, (∀ i, |u i| ≤ B) →
      (∫⁻ s, signedFamilyConditionalTV hM hB zPlus zMinus δ K (A.runStage s u n,u) ∂ν) ≤ τ) :
    ENNReal.ofReal (1/(128*B) - (2*M:ℝ)*Real.exp (-(d:ℝ)/8)) *
      (1-ENNReal.ofReal (Real.exp (-(M:ℝ)/32))) ≤ τ := by
  classical
  let G := stdGaussian (Euc M)
  let C := gaussianCoordinateBox (m:=M) B
  let U := A.stageObservedLaw ν n
  let a := stageDecodedEstimator B (nearestDecoder (signedLabeledCenter zPlus zMinus) j₀) K
  let E := (smallReconstructionEvent a)ᶜ
  let c := ENNReal.ofReal (1/(128*B) - (2*M:ℝ)*Real.exp (-(d:ℝ)/8))
  let r := fun p : S × Euc M => (A.runStage p.1 p.2 n,p.2)
  have hr : Measurable r := (A.measurable_runStage n).prodMk measurable_snd
  have hE : MeasurableSet E := (smallReconstructionEvent_measurable
    (stageDecodedEstimator_measurable _ _ _)).compl
  let F : Set (Stage × Euc M) := Prod.snd ⁻¹' C
  have hF := (gaussianCoordinateBox_measurable (m:=M) B).preimage
    (measurable_snd : Measurable (Prod.snd : Stage × Euc M → Euc M))
  have hFmass : U F=G C := by
    change U (Prod.snd ⁻¹' C)=_
    rw [← Measure.map_apply measurable_snd (gaussianCoordinateBox_measurable B),
      A.original_latent_marginal ν n]
  let μ := gaussianStageConditioned A ν n B
  let _ := gaussianStageConditioned_probability (n:=n) A ν B hBox
  have hSmall : μ (smallReconstructionEvent a) ≤ ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) :=
    adaptive_linear_small_reconstruction_conditioned hM hCap A ν a
      (stageDecodedEstimator_measurable _ _ _) hBox
  have hLower : (1-ENNReal.ofReal (Real.exp (-(M:ℝ)/32))) ≤ μ E := by
    change _ ≤ μ (smallReconstructionEvent a)ᶜ
    rw [measure_compl (smallReconstructionEvent_measurable
      (stageDecodedEstimator_measurable _ _ _)) (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left hSmall _
  apply (mul_le_mul' le_rfl hLower).trans
  have hGc0 : G C ≠ 0 := ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hBox).ne'
  have hGc1 : G C ≠ ∞ := measure_ne_top _ _
  suffices H : c*U (E∩F) ≤ τ*G C by
    change c*((U F)⁻¹ • U.restrict F) E ≤ τ
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE,hFmass,← mul_left_comm]
    exact (mul_le_mul' le_rfl H).trans_eq (by
      rw [mul_left_comm,ENNReal.inv_mul_cancel hGc0 hGc1,mul_one])
  change c*(A.stageObservedLaw ν n) (E∩F) ≤ _
  rw [A.stageObservedLaw_eq_map_runStage,Measure.map_apply hr (hE.inter hF)]
  let Q := r ⁻¹' (E∩F)
  have hQ : MeasurableSet Q := (hE.inter hF).preimage hr
  change c*(ν.prod G) Q ≤ _
  rw [Measure.prod_apply_symm hQ]
  have hjoint : Measurable (fun u : Euc M => ν ((fun s => (s,u)) ⁻¹' Q)) :=
    measurable_measure_prodMk_right hQ
  rw [← lintegral_const_mul c hjoint,← setLIntegral_const,← lintegral_indicator (gaussianCoordinateBox_measurable B)]
  apply lintegral_mono
  intro u
  by_cases hu : u∈C
  · rw [indicator_of_mem hu]
    change c*ν ((fun s => (s,u)) ⁻¹' Q) ≤ τ
    have hSec : MeasurableSet ((fun s : S => (s,u)) ⁻¹' Q) :=
      hQ.preimage measurable_prodMk_right
    rw [← setLIntegral_const,← lintegral_indicator hSec]
    apply (lintegral_mono ?_).trans (hUniform u hu)
    intro s
    by_cases hs : s∈(fun s => (s,u)) ⁻¹' Q
    · rw [indicator_of_mem hs]
      let p := r (s,u)
      have hLarge : (M:ℝ)/64 < ∑ i, |u i-a p.1 i| := lt_of_not_ge hs.1
      change (M:ℝ)/64 < ∑ i, |u i-signedPairEstimate B
        ((K.map (nearestDecoder (signedLabeledCenter zPlus zMinus) j₀)) p.1) i| at hLarge
      rw [Kernel.map_apply _ (nearestDecoder_measurable _ _)] at hLarge
      have hDecode := signedPair_terminal_reconstruction hM hB u hu zPlus zMinus j₀ hδ hSep (K p.1)
      have hb : 0 < (2*B*M:ℝ) := mul_pos (mul_pos (by norm_num) hB) (Nat.cast_pos.mpr hM)
      have hC : (M:ℝ)/64/(2*B*M) = 1/(128*B) := by field_simp; ring
      have H := ((div_lt_div_iff_of_pos_right hb).2 hLarge).le.trans hDecode
      rw [hC] at H
      change c ≤ signedFamilyConditionalTV hM hB zPlus zMinus δ K p
      have hp : ∀ i, |p.2 i| ≤ B := hu
      rw [signedFamilyConditionalTV,dite_eq_left hp]
      exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.2 H)
    · rw [indicator_of_notMem hs]
      exact zero_le
  · rw [indicator_of_notMem hu]
    change c*ν ((fun s => (s,u)) ⁻¹' Q) ≤ 0
    have hEmpty : (fun s : S => (s,u)) ⁻¹' Q = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro s hs
      exact hu hs.2
    rw [hEmpty,measure_empty,mul_zero]

end
end DiffusionLower.Revision20261203
