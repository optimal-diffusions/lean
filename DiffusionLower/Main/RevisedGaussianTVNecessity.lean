import DiffusionLower.Main.RevisedGaussianNecessity

/-! Sharper total-variation score feasibility from the literal common
Gaussian field, separately from the rare-atom forward-KL result. -/
open MeasureTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

private theorem tvPoint_intrinsic {d : ℕ} {D δ C : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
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

private def tvActualPaired {d : ℕ} (hd : 0 < d) {D δ esc : ℝ} (hδ : 0 < δ)
    (hD : 1 ≤ D) (hmom : esc^2*δ ≤ (d:ℝ)) (sg : Bool) : Input d D δ esc :=
  TwoGaussians.modelInput hδ hD
    (if sg then TwoGaussians.shift d hd δ esc else -TwoGaussians.shift d hd δ esc)
    (by split <;> simp only [norm_neg, TwoGaussians.norm_shift_sq' hd hδ.le] <;> exact le_rfl)
    (by split <;> simp only [norm_neg, TwoGaussians.norm_shift_sq' hd hδ.le] <;> exact hmom)

private theorem tvPairedInput_mem_intrinsicBoth {d : ℕ} (hd : 0 < d) {D δ esc C : ℝ}
    (hδ : 0 < δ) (hD : 1 ≤ D) (hC : 1 ≤ C) (hmom : esc^2*δ ≤ (d:ℝ)) (b : Bool) :
    tvActualPaired hd hδ hD hmom b ∈ intrinsicBothScoresClass d D δ esc C := by
  have he : (TwoGaussians.commonScore : Field d) = pointField (0:Euc d) := by
    funext t x
    simp only [TwoGaussians.commonScore,pointField,zero_sub,smul_neg]
  refine ⟨⟨?_,?_⟩,?_⟩
  · change IsSmoothField d TwoGaussians.commonScore
    rw [he]
    exact isSmoothField_pointField 0
  · change SpatialLipschitzOn δ (C*D/δ) TwoGaussians.commonScore
    rw [he]
    exact tvPoint_intrinsic hD hδ hC _
  · intro t ht x y
    change ‖exactScore (Measure.dirac (if b then TwoGaussians.shift d hd δ esc else
        -TwoGaussians.shift d hd δ esc)) t x -
      exactScore (Measure.dirac (if b then TwoGaussians.shift d hd δ esc else
        -TwoGaussians.shift d hd δ esc)) t y‖ ≤ _
    rw [exactScore_dirac (hδ.trans_le ht)]
    exact tvPoint_intrinsic hD hδ hC _ t ht x y

/-- Even with the entire common field, any output incurs TV at least
a constant times the score tolerance. Both exact scores and the common
approximate score meet the literal smooth-class spatial bound. -/
theorem gaussian_entire_common_score_tv
    {d : ℕ} (hd : 0 < d) {D δ esc C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (he : esc ∈ Set.Icc (0:ℝ) 1) :
    ∀ (Q : Measure (Euc d)) [IsProbabilityMeasure Q],
      ∃ I : Input d D δ esc, I ∈ intrinsicBothScoresClass d D δ esc C ∧
        I.field = TwoGaussians.commonScore ∧
        TwoGaussians.centralDensity*esc ≤ totalVariationDistance I.target Q := by
  intro Q _
  have hs : esc^2 ≤ 1 := by nlinarith [mul_self_le_mul_self he.1 he.2]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmom : esc^2*δ ≤ (d:ℝ) := by
    have h := mul_le_mul hs hδ' hδ.le (show (0:ℝ)≤1 by norm_num)
    exact (h.trans_eq (one_mul (1:ℝ))).trans hd1
  let I (b : Bool) := tvActualPaired hd hδ hD hmom b
  let T := TwoGaussians.positiveHalfspace hd
  have hT : MeasurableSet T := TwoGaussians.measurableSet_positiveHalfspace hd
  have hGap : 2*(TwoGaussians.centralDensity*esc) ≤
      (I true).target.real T - (I false).target.real T := by
    change _ ≤ (TwoGaussians.gaussian δ (TwoGaussians.shift d hd δ esc)).real T -
      (TwoGaussians.gaussian δ (-TwoGaussians.shift d hd δ esc)).real T
    rw [TwoGaussians.gaussian_shift_halfspace hd hδ, TwoGaussians.gaussian_neg_shift_halfspace hd hδ]
    linarith [TwoGaussians.normalCDF_gap_lower he]
  have hBoth (b : Bool) : I b ∈ intrinsicBothScoresClass d D δ esc C :=
    tvPairedInput_mem_intrinsicBoth hd hδ hD hC hmom b
  let q := Q.real T
  by_cases h : TwoGaussians.centralDensity*esc ≤ (I true).target.real T-q
  · exact ⟨I true,hBoth true,rfl,h.trans ((le_abs_self _).trans
      (abs_measureReal_sub_le_totalVariationDistance (I true).target Q T hT))⟩
  · refine ⟨I false,hBoth false,rfl,?_⟩
    have h' : TwoGaussians.centralDensity*esc ≤ q-(I false).target.real T := by linarith
    refine h'.trans ((le_abs_self _).trans ?_)
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_totalVariationDistance (I false).target Q T hT

private theorem gaussian_tv_congr_right {X : Type*} [MeasurableSpace X] (P Q Q' : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (h : Q = Q') : totalVariationDistance P Q = totalVariationDistance P Q' := by
  subst Q'
  rfl

/-- For the sharper linear TV feasibility bound there is no rare-event
packing loss, no termination or count hypothesis, and no KL assumption. -/
theorem gaussian_score_necessity_tv {d : ℕ} (hd : 0 < d) {D δ esc C eps : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (he : esc ∈ Set.Icc (0:ℝ) 1) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hClass : intrinsicBothScoresClass d D δ esc C ⊆ S)
    (hTV : positiveTVOn A μ S ≤ eps) :
    esc ≤ eps / TwoGaussians.centralDensity := by
  let s : Field d := TwoGaussians.commonScore
  let f : PositiveQuery d → Euc d := s.onQueries ∘ Subtype.val
  have hs : Measurable s.onQueries := by
    change Measurable (fun q : Query d => -(q.1⁻¹ • q.2))
    fun_prop
  have hf : Measurable f := hs.comp measurable_subtype_coe
  let Q := μ.map (A.result f)
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (A.measurable_result' hf).aemeasurable).2 inferInstance
  obtain ⟨I,hI,hfield,hgap⟩ := gaussian_entire_common_score_tv hd hδ hδ' hD hC he Q
  let J : S := ⟨I,hClass hI⟩
  have hQEq : Q = positiveOutput A μ I := by
    unfold Q positiveOutput f Input.positiveOracle Input.oracle s
    rw [hfield]
  rw [gaussian_tv_congr_right I.target Q (positiveOutput A μ I) hQEq] at hgap
  exact (le_div_iff₀ TwoGaussians.centralDensity_pos).2
    (by simpa only [mul_comm] using (hgap.trans ((positive_tv_le_on A μ S J).trans hTV)))

end
end DiffusionLower.RevisedPadding
