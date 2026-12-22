import DiffusionLower.Revision20261203.PreprocessingLabeledOriginalProtocol
import DiffusionLower.Revision20261203.PreprocessingRemark38UniformProtocol

/-! Generic transport of a unit-terminal ambient input to physical δ.
Unbounded finite-moment representatives are allowed. The full
positive-variance oracle, not just its promised range, is transported. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1450000

variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {δ esc C : ℝ}

def unitDilationInput (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (I : Input d d 1 esc) :
    Input d d δ esc := by
  let P := Cloud.dilate (sqrt δ) I.prior
  let s := Cloud.dilateField (sqrt δ) I.field
  refine ⟨P,s,⟨?_,?_,SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ P.support⟩,?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (δ:=δ)).aemeasurable).2 inferInstance
  · change (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂I.prior.map (physicalPosition δ))≤_
    rw [lintegral_map (by fun_prop) physicalPosition_measurable]
    refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)).trans I.prior_ok.second_moment
    rw [physicalPosition,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      mul_pow,sq_sqrt hδ.le]
    exact mul_le_of_le_one_left (sq_nonneg _) hδ1
  · exact Cloud.Revised.admissibleField_dilation hδ I.prior I.field I.field_ok.measurable I.field_ok.score_error

theorem unitDilationInput_regular (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (I : Input d d 1 esc)
    (hI : I∈revisedBothScoresClass d d 1 esc C) :
    unitDilationInput hd hδ hδ1 I∈revisedBothScoresClass d d δ esc C := by
  obtain ⟨⟨hS,hA⟩,hT⟩ := hI
  have hA' : SpatialLipschitzOn 1 (C*d) I.field := by simpa only [div_one] using hA
  have hT' : SpatialLipschitzOn 1 (C*d) (exactScore I.prior) := by simpa only [div_one] using hT
  refine ⟨⟨Cloud.Revised.smooth_dilate hδ I.field hS,labeledSpatial_dilate_unit hδ I.field hA'⟩,?_⟩
  intro t ht x y
  have he z : exactScore (Cloud.dilate (sqrt δ) I.prior) t z=
      Cloud.dilateField (sqrt δ) (exactScore I.prior) t z := by
    rw [Cloud.exactScore_dilate (sqrt_pos.2 hδ) (hδ.trans_le ht)]
    rfl
  change ‖exactScore (Cloud.dilate (sqrt δ) I.prior) t x -
    exactScore (Cloud.dilate (sqrt δ) I.prior) t y‖≤_
  rw [he x,he y]
  exact labeledSpatial_dilate_unit hδ _ hT' t ht x y

theorem unitDilationInput_oracle (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (I : Input d d 1 esc) :
    (unitDilationInput hd hδ hδ1 I).positiveOracle=physicalReply δ I.positiveOracle hδ := by
  funext q
  change (sqrt δ)⁻¹ • I.field (q.val.1/(sqrt δ)^2) ((sqrt δ)⁻¹ • q.val.2)=
    (sqrt δ)⁻¹ • I.field (q.val.1/δ) ((sqrt δ)⁻¹ • q.val.2)
  rw [sq_sqrt hδ.le]

theorem unitDilationTrainingLaw (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (I : Input d d 1 esc)
    (kind : TrainingKind) (offline : Measure Ω) [IsProbabilityMeasure offline] :
    (originalTrainingLaw (N:=N) kind 1 I.prior offline).map (physicalOfflineSeed δ)=
      originalTrainingLaw kind δ (unitDilationInput hd hδ hδ1 I).prior offline := by
  let μ : Measure (PairData d N) := trainingLaw N (diffusionObservation kind 1 I.prior)
  let g : PairData d N → PairData d N := physicalDataset δ
  have hg : Measurable g := physicalDataset_measurable
  have hD : μ.map g=trainingLaw N
      (diffusionObservation kind δ (Cloud.dilate (sqrt δ) I.prior)) := by
    change (Measure.pi (fun _ : Fin N => diffusionObservation kind 1 I.prior)).map (physicalDataset δ)=_
    let τ := labeledNormalizedTrainingTime kind
    have nLaw : smoothed I.prior τ=diffusionObservation kind 1 I.prior := by
      simpa only [one_mul] using labeledNormalization_eq_observation kind 1 I.prior
    have pLaw : smoothed (Cloud.dilate (sqrt δ) I.prior) (δ*τ)=
        diffusionObservation kind δ (Cloud.dilate (sqrt δ) I.prior) :=
      labeledNormalization_eq_observation kind δ _
    have H := actual_iid_normalize_physical_training (N:=N) hδ I.prior (fun _ => τ)
      (fun _ => labeledNormalizedTrainingTime_nonneg kind)
    simpa only [nLaw,pLaw,trainingLaw] using H
  change (μ.prod offline).map (Prod.map g id)=
    (trainingLaw N (diffusionObservation kind δ (Cloud.dilate (sqrt δ) I.prior))).prod offline
  rw [← Measure.map_prod_map _ _ hg measurable_id,Measure.map_id,hD]

end
end DiffusionLower.Revision20261203
