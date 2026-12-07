import DiffusionLower.Dense.RevisedTheorem41Public
import DiffusionLower.Dense.RevisedJointSmooth
import DiffusionLower.Dense.RevisedSpatialRegularity
import DiffusionLower.Cloud.RevisedPointwiseDilation

/-! The actual Section 4 hard family satisfies the simultaneous cap (2.4). -/

open MeasureTheory
open scoped ENNReal ContDiff

namespace DiffusionLower.Dense.Revised
noncomputable section

def denseSpatialConstant : ℝ := 5 + correctionDerivativeConstant

theorem one_le_denseSpatialConstant : 1 ≤ denseSpatialConstant := by
  unfold denseSpatialConstant
  linarith [correctionDerivativeConstant_pos]

variable {d M : ℕ} {δ esc β K A₀ : ℝ}

private theorem widen_cap (hd : 0 < d) (hδ : 0 < δ) {b : ℝ}
    (hb : b ≤ (4+correctionDerivativeConstant)*(d:ℝ)) (s : Field d)
    (hs : SpatialLipschitzOn δ ((1+b)/δ) s) :
    SpatialLipschitzOn δ (denseSpatialConstant*d/δ) s := by
  intro t ht x y
  apply (hs t ht x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ hδ.le
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  unfold denseSpatialConstant
  nlinarith

private theorem exactScore_dilated_spatial (hd : 0 < d) (hδ : 0 < δ)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) :
    SpatialLipschitzOn δ (denseSpatialConstant*d/δ)
      (exactScore (Cloud.dilate (Real.sqrt δ) ν)) := by
  have hraw : ∀ t, 0 < t → ∀ x y : Euc d, ‖exactScore ν t x-exactScore ν t y‖ ≤
      (t⁻¹+(4*(d:ℝ))/t^2)*‖x-y‖ := by
    intro t ht x y
    simpa only [Real.sq_sqrt (by positivity : (0:ℝ)≤d)] using
      norm_sub_exactPhysicalScore_le ν (Real.sqrt_nonneg _) ht hν x y
  have hphys : ∀ t, 0 < t → ∀ x y : Euc d,
      ‖exactScore (Cloud.dilate (Real.sqrt δ) ν) t x -
        exactScore (Cloud.dilate (Real.sqrt δ) ν) t y‖ ≤
        (t⁻¹+δ*(4*(d:ℝ))/t^2)*‖x-y‖ := by
    intro t ht x y
    rw [Cloud.exactScore_dilate (Real.sqrt_pos.2 hδ) ht,
      Cloud.exactScore_dilate (Real.sqrt_pos.2 hδ) ht]
    exact Cloud.Revised.spatial_dilate hδ _ hraw ht x y
  apply widen_cap hd hδ _ _ (Cloud.Revised.spatial_uniform_of_variance hδ
    (by positivity : 0 ≤ 4*(d:ℝ)) _ hphys)
  nlinarith [mul_nonneg correctionDerivativeConstant_pos.le (by positivity : (0:ℝ) ≤ d)]

private theorem rawReferenceField_smooth (hd : 0 < d) : IsSmoothField d (rawReferenceField d) := by
  intro q hq
  have hp : 0 < q.1 := hq
  apply ContDiffAt.contDiffWithinAt
  have h := SquareRoot.Revised.contDiffAt_referenceField (show 1 ≤ d from hd) hp
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_positiveTime d).mem_nhds hp] with p hp'
  have hp'' : 0 < p.1 := hp'
  simpa only [rawReferenceField, ite_eq_left hp''] using
    (SquareRoot.Revised.referenceField_eq (show 1 ≤ d from hd) hp'' p.2).symm

theorem referenceInput_mem_revisedBothScoresClass (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    referenceInput (esc:=esc) hd hδ hδ' ∈ revisedBothScoresClass d (d:ℝ) δ esc denseSpatialConstant := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have he := exactScore_dilated_spatial hd hδ _ (Cloud.Revised.ae_norm_reference_le d)
  refine ⟨⟨Cloud.Revised.smooth_dilate hδ _ (rawReferenceField_smooth hd), ?_⟩, he⟩
  intro t ht x y
  have ht' : 0 < t := hδ.trans_le ht
  have hT : 0 < t/(Real.sqrt δ)^2 := div_pos ht' (sq_pos_of_pos (Real.sqrt_pos.2 hδ))
  change ‖Cloud.dilateField (Real.sqrt δ) (rawReferenceField d) t x -
    Cloud.dilateField (Real.sqrt δ) (rawReferenceField d) t y‖ ≤ _
  have h := he t ht x y
  simpa only [Cloud.dilateField, rawReferenceField, ite_eq_left hT,
    Cloud.exactScore_dilate (Real.sqrt_pos.2 hδ) ht'] using h

theorem denseInput_mem_revisedBothScoresClass (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀) (hScore : 2*budget d A₀ β K ≤ esc^2) :
    denseInput hd hM C hδ hδ' hβ hβ' hK hA₀ hScore ∈
      revisedBothScoresClass d (d:ℝ) δ esc denseSpatialConstant := by
  let _ := isProbabilityMeasure_prior hd hM C hβ.le (hβ'.trans (by norm_num))
  let s := oracle C β K (budget d A₀ β K)
  let b := (4+correctionDerivativeConstant)*(d:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity [correctionDerivativeConstant_pos]
  have hraw : ∀ t, 0 < t → ∀ x y : Euc d, ‖s t x-s t y‖ ≤ (t⁻¹+b/t^2)*‖x-y‖ :=
    fun _ ht x y => norm_sub_oracle_le hd hM C hβ.le hβ' (zero_lt_one.trans_le hK) ht _ x y
  have hphys := fun t ht x y => Cloud.Revised.spatial_dilate hδ s hraw (t:=t) ht x y
  refine ⟨⟨Cloud.Revised.smooth_dilate hδ s
    (contDiffOn_oracle hd hM C K (budget d A₀ β K) hβ.le hβ'), ?_⟩,
    exactScore_dilated_spatial hd hδ _ (ae_norm_prior_le C β)⟩
  exact widen_cap hd hδ (b:=b) le_rfl _ (Cloud.Revised.spatial_uniform_of_variance hδ hb _ hphys)

universe u

/-- The same Section 4 bound for the subclass with joint smoothness and the
literal common spatial bound on both scores from (2.4). -/
theorem regular_accuracy_dependent :
    ∃ d₀ : ℕ, ∃ cQuery cTail CTail esc₀ eps₀ CLip : ℝ,
      1 ≤ d₀ ∧ 0 < cQuery ∧ 0 < cTail ∧ 0 < CTail ∧ 0 < esc₀ ∧ 0 < eps₀ ∧ 0 < CLip ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (δ esc eps : ℝ), 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ esc₀ → 0 < eps → eps ≤ eps₀ →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := revisedBothScoresClass d (d:ℝ) δ esc CLip
          positiveTerminatesOn A μ S →
          positiveSquaredHellingerOn A μ S ≤ eps^2 →
          ENNReal.ofReal (cQuery*max 1 ((d:ℝ)*esc^2/
            (eps^2+CTail*Real.exp (-cTail*(d:ℝ))))) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,h₀,hd⟩ := exists_dense_dimension_threshold
  refine ⟨d₀, countConstant, tailRate, 2, 1, 1/16, denseSpatialConstant,
    h₀,countConstant_pos,tailRate_pos,by norm_num,by norm_num,by norm_num,
    zero_lt_one.trans_le one_le_denseSpatialConstant,?_⟩
  intro d hD δ esc eps hδ hδ' _ _ he he' Ω _ A μ _ S hTerm hAcc
  obtain ⟨h₁,h₂,h₃⟩ := hd d hD
  have hdp : 0 < d := h₀.trans hD
  apply accuracy_dependent_of_membership hdp h₁ h₂ h₃ hδ hδ' he he' A μ _
    (literalSignInput_mem_revisedBothScoresClass hdp (by exact_mod_cast hdp) hδ hδ'
      one_le_denseSpatialConstant)
    (referenceInput_mem_revisedBothScoresClass hdp hδ hδ') _ hTerm hAcc
  intro C K hK hScore
  exact denseInput_mem_revisedBothScoresClass _ _ C hδ hδ' _ _ hK A₀_pos hScore

end
end DiffusionLower.Dense.Revised
