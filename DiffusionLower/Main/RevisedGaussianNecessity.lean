import DiffusionLower.Main.RevisedPadding
import DiffusionLower.Reduction.RevisedFirstQuery
import DiffusionLower.Ambiguity.TwoGaussiansTail

/-! The same-class two-Gaussian ambiguity in both KL orders. -/
open MeasureTheory InformationTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

private theorem point_intrinsic {d : ℕ} {D δ C : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    (hC : 1 ≤ C) (p : Euc d) :
    SpatialLipschitzOn δ (C*D/δ) (pointField p) := by
  intro t ht x y
  have ht' : 0 < t := hδ.trans_le ht
  have hb : t⁻¹ ≤ C*D/δ := by
    apply (inv_anti₀ hδ ht).trans
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
  unfold pointField
  rw [← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht')]
  have he : (p-x)-(p-y) = -(x-y) := by abel
  rw [he,norm_neg]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private def actualPaired {d : ℕ} (hd : 0 < d) {D δ esc : ℝ} (hδ : 0 < δ)
    (hD : 1 ≤ D) (hmom : esc^2*δ ≤ (d:ℝ)) (sg : Bool) : Input d D δ esc :=
  TwoGaussians.modelInput hδ hD
    (if sg then TwoGaussians.shift d hd δ esc else -TwoGaussians.shift d hd δ esc)
    (by split <;> simp only [norm_neg, TwoGaussians.norm_shift_sq' hd hδ.le] <;> exact le_rfl)
    (by split <;> simp only [norm_neg, TwoGaussians.norm_shift_sq' hd hδ.le] <;> exact hmom)

private theorem actualPaired_oracle {d : ℕ} (hd : 0 < d) {D δ esc : ℝ}
    (hδ : 0 < δ) (hD : 1 ≤ D) (hmom : esc^2*δ ≤ (d:ℝ)) (b : Bool) :
    (actualPaired hd hδ hD hmom b).positiveOracle =
      fun q : PositiveQuery d => TwoGaussians.commonScore q.val.1 q.val.2 := rfl

theorem pairedInput_mem_intrinsicBoth {d : ℕ} (hd : 0 < d) {D δ esc C : ℝ}
    (hδ : 0 < δ) (hD : 1 ≤ D) (hC : 1 ≤ C) (hmom : esc^2*δ ≤ (d:ℝ)) (b : Bool) :
    actualPaired hd hδ hD hmom b ∈ intrinsicBothScoresClass d D δ esc C := by
  have he : (TwoGaussians.commonScore : Field d) = pointField (0:Euc d) := by
    funext t x
    simp only [TwoGaussians.commonScore,pointField,zero_sub,smul_neg]
  refine ⟨⟨?_,?_⟩,?_⟩
  · change IsSmoothField d TwoGaussians.commonScore
    rw [he]
    exact isSmoothField_pointField 0
  · change SpatialLipschitzOn δ (C*D/δ) TwoGaussians.commonScore
    rw [he]
    exact point_intrinsic hD hδ hC _
  · intro t ht x y
    change ‖exactScore (Measure.dirac (if b then TwoGaussians.shift d hd δ esc else
        -TwoGaussians.shift d hd δ esc)) t x -
      exactScore (Measure.dirac (if b then TwoGaussians.shift d hd δ esc else
        -TwoGaussians.shift d hd δ esc)) t y‖ ≤ _
    rw [exactScore_dirac (hδ.trans_le ht)]
    exact point_intrinsic hD hδ hC _ t ht x y

def gaussianFeasibilityConstant : ℝ := (TwoGaussians.centralDensity^2)⁻¹

theorem gaussianFeasibilityConstant_pos : 0 < gaussianFeasibilityConstant :=
  inv_pos.mpr (sq_pos_of_pos TwoGaussians.centralDensity_pos)

private theorem sameOutput_score_necessity {d : ℕ} (hd : 0 < d) {δ esc eps : ℝ}
    (hδ : 0 < δ) (he : esc ∈ Set.Icc (0:ℝ) 1) (heps : 0 ≤ eps)
    (q : ℝ)
    (hP : |(TwoGaussians.gaussian δ (TwoGaussians.shift d hd δ esc)).real
      (TwoGaussians.positiveHalfspace hd)-q| ≤ eps)
    (hN : |(TwoGaussians.gaussian δ (-TwoGaussians.shift d hd δ esc)).real
      (TwoGaussians.positiveHalfspace hd)-q| ≤ eps) :
    esc^2 ≤ gaussianFeasibilityConstant*eps^2 := by
  rw [TwoGaussians.gaussian_shift_halfspace hd hδ] at hP
  rw [TwoGaussians.gaussian_neg_shift_halfspace hd hδ] at hN
  have hgap := TwoGaussians.normalCDF_gap_lower he
  have hle : TwoGaussians.centralDensity*esc ≤ eps := by
    have h1 := (abs_le.mp hP).2
    have h2 := (abs_le.mp hN).1
    linarith
  have hU := (sq_le_sq₀ (mul_nonneg TwoGaussians.centralDensity_pos.le he.1) heps).2 hle
  rw [mul_pow] at hU
  unfold gaussianFeasibilityConstant
  apply (le_inv_mul_iff₀ (sq_pos_of_pos TwoGaussians.centralDensity_pos)).2
  simpa only [mul_comm] using hU


set_option maxHeartbeats 500000 in
theorem gaussian_score_necessity {d : ℕ} (hd : 0 < d) {D δ esc C eps : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (he : esc ∈ Set.Icc (0:ℝ) 1) (heps : 0 ≤ eps)
    {Ω : Type*} [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKL : positiveForwardKLOn A μ (intrinsicBothScoresClass d D δ esc C) ≤ ENNReal.ofReal (eps^2) ∨
      positiveReverseKLOn A μ (intrinsicBothScoresClass d D δ esc C) ≤ ENNReal.ofReal (eps^2)) :
    esc^2 ≤ gaussianFeasibilityConstant*eps^2 := by
  let S := intrinsicBothScoresClass d D δ esc C
  have hs : esc^2 ≤ 1 := by nlinarith [mul_self_le_mul_self he.1 he.2]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmom : esc^2*δ ≤ (d:ℝ) := by
    have h := mul_le_mul hs hδ' hδ.le (show (0:ℝ)≤1 by norm_num)
    exact (h.trans_eq (one_mul (1:ℝ))).trans hd1
  let I (b : Bool) : S := ⟨actualPaired hd hδ hD hmom b,
    pairedInput_mem_intrinsicBoth hd hδ hD hC hmom b⟩
  let Q := positiveOutput A μ (I true).val
  have htv (b : Bool) : totalVariationDistance (I b).val.target
      (positiveOutput A μ (I b).val) ≤ eps := by
    rcases hKL with hF | hR
    · have h := (positive_forwardKL_le_on A μ S (I b)).trans hF
      simpa only [Real.sqrt_sq heps] using totalVariationDistance_le_sqrt_of_klDiv_le
        _ _ (eps^2) (sq_nonneg eps) h
    · rw [totalVariationDistance_comm]
      have h := (positive_reverseKL_le_on A μ S (I b)).trans hR
      simpa only [Real.sqrt_sq heps] using totalVariationDistance_le_sqrt_of_klDiv_le
        _ _ (eps^2) (sq_nonneg eps) h
  let T := TwoGaussians.positiveHalfspace hd
  have hT : MeasurableSet T := TwoGaussians.measurableSet_positiveHalfspace hd
  have hp (b : Bool) :
      |(I b).val.target.real T - (positiveOutput A μ (I b).val).real T| ≤ eps :=
    (abs_measureReal_sub_le_totalVariationDistance (I b).val.target
      (positiveOutput A μ (I b).val) T hT).trans (htv b)
  have hO (b : Bool) : positiveOutput A μ (I b).val = Q := by
    unfold Q positiveOutput
    have hO₁ : (I b).val.positiveOracle =
        fun q : PositiveQuery d => TwoGaussians.commonScore q.val.1 q.val.2 :=
      actualPaired_oracle hd hδ hD hmom b
    have hO₂ : (I true).val.positiveOracle =
        fun q : PositiveQuery d => TwoGaussians.commonScore q.val.1 q.val.2 :=
      actualPaired_oracle hd hδ hD hmom true
    rw [hO₁,hO₂]
  have hP := hp true
  have hN := hp false
  rw [hO true] at hP
  rw [hO false] at hN
  exact sameOutput_score_necessity hd hδ he heps (Q.real T) hP hN

end
end DiffusionLower.RevisedPadding
