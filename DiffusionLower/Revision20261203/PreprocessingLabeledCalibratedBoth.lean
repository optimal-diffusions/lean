import DiffusionLower.Revision20261203.PreprocessingLabeledRawRegularity
import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedEndpoint
import DiffusionLower.Revision20261203.PreprocessingSineLabelLipschitz
import DiffusionLower.Model.RevisedScoreDerivative

/-! Close the manuscript's simultaneous spatial regularity restriction
for the calibrated moderately accurate labeled family. Only one fixed
absolute smooth-cutoff derivative bound enters the constant. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000

open Dense.Revised (κ cloudCount correctionDerivativeConstant)
variable {m r : ℕ}

def labeledFixedLip : ℝ := Classical.choose cutoff_exists_absolute_lipschitz
theorem labeledFixedLip_spec :
    0≤labeledFixedLip ∧ ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤labeledFixedLip*|x-y| :=
  Classical.choose_spec cutoff_exists_absolute_lipschitz

def labeledBothScoreC : ℝ := 3072+correctionDerivativeConstant+8*labeledFixedLip

theorem labeledBothScoreC_ge : (3072:ℝ)≤labeledBothScoreC := by
  unfold labeledBothScoreC
  linarith only [Dense.Revised.correctionDerivativeConstant_pos,labeledFixedLip_spec.1]

theorem labeledSpatial_dilate_unit {d : ℕ} {δ C : ℝ} (hδ : 0<δ) (s : Field d)
    (H : SpatialLipschitzOn 1 C s) :
    SpatialLipschitzOn δ (C/δ) (Cloud.dilateField (sqrt δ) s) := by
  let l := sqrt δ
  have hl : 0<l := sqrt_pos.2 hδ
  have hD : l^2=δ := sq_sqrt hδ.le
  intro t ht x y
  have hT : 1≤t/l^2 := by rw [hD]; exact (one_le_div hδ).2 ht
  have h := H _ hT (l⁻¹ • x) (l⁻¹ • y)
  change ‖l⁻¹ • s (t/l^2) (l⁻¹ • x)-l⁻¹ • s (t/l^2) (l⁻¹ • y)‖≤_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hl)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hl.le)).trans_eq ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hl),← hD]
  field_simp [hl.ne']

theorem concreteLabeledSpatialGate_abs_lip (x y : ℝ) :
    |concreteLabeledSpatialGate x-concreteLabeledSpatialGate y|≤(4*labeledFixedLip)*|x-y| := by
  unfold concreteLabeledSpatialGate
  refine (labeledFixedLip_spec.2 (4*x-1) (4*y-1)).trans_eq ?_
  rw [show (4*x-1)-(4*y-1)=4*(x-y) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  ring

theorem actual_labeled_calibrated_both_scores_regular {u esc δ : ℝ}
    (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) (hC : CalibratedLabeledCenterGeometry m r c)
    (hδ : 0<δ) (hδ1 : δ≤1) (hK : 1≤calibratedModerateK m u esc) :
    ∀ᵐ books ∂calibratedModerateBooks m u, ∃ W : Input (r+m) (r+m) δ esc,
      W.prior=Cloud.dilate (sqrt δ) (ambientLabeledDensePrior c books (labeledModerateMass u)) ∧
      W.field=Cloud.dilateField (sqrt δ) (fixedGateDenseRawField c books labeledAbsT (labeledModerateMass u)
        (calibratedModerateK m u esc) (calibratedModerateE m u esc)) ∧
      W∈revisedBothScoresClass (r+m) (r+m) δ esc labeledBothScoreC := by
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  have H0 := labeled_calibrated_admissible_retained_experiment H c hC hδ hδ1 hK
  filter_upwards [H0] with books ⟨W,hP,hF,hSmooth⟩
  let β := labeledModerateMass u
  let K := calibratedModerateK m u esc
  let E := calibratedModerateE m u esc
  let s := fixedGateDenseRawField c books labeledAbsT β K E
  let D : ℝ := (r+m:ℕ)
  have hD : 1≤D := by unfold D; exact_mod_cast (show 1≤r+m by have hm := H.positiveM; omega)
  have hG : 0≤labeledFixedLip := labeledFixedLip_spec.1
  have hX : 0≤correctionDerivativeConstant := Dense.Revised.correctionDerivativeConstant_pos.le
  have hb : 0≤β := H.positiveMass.le
  have hB : β≤1/2 := H.massCap
  refine ⟨W,hP,hF,⟨⟨hSmooth,?_⟩,?_⟩⟩
  · have HF : W.field=Cloud.dilateField (sqrt δ) s := hF
    rw [HF]
    apply labeledSpatial_dilate_unit hδ
    intro t ht y z
    have ht0 : 0<t := zero_lt_one.trans_le ht
    have hVec (y : Euc (r+m)) : s t y=actualLabeledDenseField books c labeledAbsT β K E
        concreteLabeledSpatialGate (concreteLabeledTimeGate labeledAbsT) t y :=
      actualLabeledDenseBorel_eq_at H.positiveM books c _ _ _ _ _ _ ht0 y
    rw [hVec y,hVec z]
    refine (actual_labeled_raw_spatial_bound H.positiveM H.positiveClouds books c hb hB
      (zero_lt_one.trans_le hK) labeledAbsT_pos ht0 (sqrt_nonneg r) (by positivity)
      (by positivity : 0≤sqrt r/2) (fun j => (hC.norm j).le) hC.diameter _ _
      (fun _ => concreteLabeledSpatialGate_zero) concreteLabeledSpatialGate_unit
      concreteLabeledSpatialGate_abs_lip (concreteLabeledTimeGate_unit _ _) y z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hinv : t⁻¹≤1 := (inv_le_one₀ ht0).2 ht
    have ht2 : 1≤t^2 := one_le_pow₀ ht
    have h1 : 4*(sqrt r/2)^2/t^2≤(r:ℝ) := by
      have he : 4*(sqrt r/2)^2=(r:ℝ) := by rw [div_pow,sq_sqrt (Nat.cast_nonneg r)]; ring
      rw [he]
      exact div_le_self (Nat.cast_nonneg _) ht2
    have h2 : (4+correctionDerivativeConstant)*(m:ℝ)/t^2≤(4+correctionDerivativeConstant)*m :=
      div_le_self (by positivity) ht2
    have hS : 2*sqrt (r:ℝ)*sqrt (m:ℝ)≤(r:ℝ)+m := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) r),sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),
        sq_nonneg (sqrt (r:ℝ)-sqrt (m:ℝ))]
    have hCx : 2*((4*labeledFixedLip)*(sqrt r/labeledAbsT))*(2*sqrt m/t)≤
        8*labeledFixedLip*((r:ℝ)+m) := by
      have hR := div_le_self (sqrt_nonneg (r:ℝ)) labeledAbsT_ge_one
      have hM := div_le_self (show 0≤2*sqrt (m:ℝ) by positivity) ht
      have hJ := mul_le_mul hR hM (by positivity) (sqrt_nonneg (r:ℝ))
      have hJ' := mul_le_mul_of_nonneg_left hJ (show 0≤8*labeledFixedLip by positivity)
      have hS' := mul_le_mul_of_nonneg_left hS (show 0≤8*labeledFixedLip by positivity)
      nlinarith only [hJ',hS']
    have hD' : D=(r:ℝ)+m := by unfold D; push_cast; rfl
    change _≤labeledBothScoreC*D
    rw [hD']
    unfold labeledBothScoreC
    have H1 := mul_nonneg hX (Nat.cast_nonneg (α:=ℝ) r)
    nlinarith only [hinv,h1,h2,hCx,hD,hD',H1,
      Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) m]
  · rw [hP]
    let ν := ambientLabeledDensePrior c books β
    let _ : IsProbabilityMeasure ν := ambientLabeledPrior_probability c
      (fun i => Dense.Revised.prior (books i) β)
      (fun i => Dense.Revised.isProbabilityMeasure_prior H.positiveM H.positiveClouds _ hb (hB.trans (by norm_num)))
    have hR := actual_labeled_dense_full_radius c books H.positiveM H.positiveClouds hb
      (hB.trans (by norm_num)) (fun j => (hC.norm j).le)
    have H1 : SpatialLipschitzOn 1 (labeledBothScoreC*D) (exactScore ν) := by
      intro t ht y z
      have ht0 := zero_lt_one.trans_le ht
      refine (norm_sub_exactPhysicalScore_le ν (sqrt_nonneg D) ht0 hR y z).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [sq_sqrt (by linarith only [hD])]
      have h1 := (inv_le_one₀ ht0).2 ht
      have h2 := div_le_self (show 0≤4*D by positivity) (one_le_pow₀ ht : 1≤t^2)
      have hC' := mul_le_mul_of_nonneg_right labeledBothScoreC_ge (show 0≤D by positivity)
      linarith only [h1,h2,hC',hD]
    intro t ht y z
    have hEq (v : Euc (r+m)) : exactScore (Cloud.dilate (sqrt δ) ν) t v=
        Cloud.dilateField (sqrt δ) (exactScore ν) t v := by
      rw [Cloud.exactScore_dilate (sqrt_pos.2 hδ) (hδ.trans_le ht)]
      rfl
    rw [hEq y,hEq z]
    exact labeledSpatial_dilate_unit hδ _ H1 t ht y z

end
end DiffusionLower.Revision20261203
