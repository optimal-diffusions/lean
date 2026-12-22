import DiffusionLower.Revision20261203.PreprocessingLabeledBorelField

/-! Exact overlap between the unmollified early-time gate and the
public late-time score. The interpolation coefficients are literal
convex coefficients, so the actual error introduces no overlap loss. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M d : ℕ}

theorem actual_labeled_reference_ambient_score (hm : 0<m) (c : I → Euc r)
    {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    exactScore (ambientLabeledReference c (Cloud.Revised.reference m)) t y =
      physical_score_join
        (denseLabelReferenceScore c t (physicalBlockSplit r m y).1)
        (exactScore (Cloud.Revised.reference m) t (physicalBlockSplit r m y).2) := by
  let _ := uniformPhysicalLabelPrior_probability c
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  unfold ambientLabeledReference
  rw [actual_reference_joined_score _ _ (uniformPhysicalLabelPrior_memLp c)
    (Cloud.Revised.memLp_reference hm) ht,actual_label_reference_score c ht]

theorem actual_labeled_field_convex_overlap (hm : 0<m)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T β K E : ℝ)
    (ψ ζ : ℝ → ℝ) {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    actualLabeledDenseField books c T β K E ψ ζ t y =
      (1-ζ t) • exactScore (ambientLabeledReference c (Cloud.Revised.reference m)) t y +
        ζ t • actualLabeledDenseField books c T β K E ψ (fun _ => 1) t y := by
  rw [actual_labeled_reference_ambient_score hm c ht]
  unfold actualLabeledDenseField actualLabeledDenseApprox
  simp only [one_smul]
  let z := (physicalBlockSplit r m y).1
  let x := (physicalBlockSplit r m y).2
  let a := denseLabelReferenceScore c t z
  let b := exactScore (Cloud.Revised.reference m) t x
  let F := ∑ i, ψ (denseLabelWeight c T z i) • (Dense.Revised.oracle (books i) β K E t x-b)
  change physical_score_join a (b+ζ t • F)=
    (1-ζ t) • physical_score_join a b+ζ t • physical_score_join a (b+F)
  rw [← physical_score_join_affine]
  congr 1
  simp only [smul_add,sub_smul,one_smul]
  abel

omit [Fintype I] [Nonempty I] in
theorem squared_norm_convex_real {s : ℝ} (hs : s∈Icc (0:ℝ) 1) (u v : Euc d) :
    ‖(1-s) • u+s • v‖^2 ≤ (1-s)*‖u‖^2+s*‖v‖^2 := by
  have h0 : 0≤1-s := sub_nonneg.2 hs.2
  have hNorm : ‖(1-s) • u+s • v‖ ≤ (1-s)*‖u‖+s*‖v‖ := by
    apply (norm_add_le _ _).trans_eq
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg hs.1]
  have hSquare : ((1-s)*‖u‖+s*‖v‖)^2 ≤ (1-s)*‖u‖^2+s*‖v‖^2 := by
    nlinarith only [mul_nonneg (mul_nonneg h0 hs.1) (sq_nonneg (‖u‖-‖v‖))]
  exact ((sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg h0 (norm_nonneg _))
    (mul_nonneg hs.1 (norm_nonneg _)))).2 hNorm).trans hSquare

omit [Fintype I] [Nonempty I] in
theorem actual_convex_score_risk {t s : ℝ} (_ht : 0≤t) (hs : s∈Icc (0:ℝ) 1)
    (μ : Measure (Euc d)) (u v w : Euc d → Euc d)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖((1-s) • u x+s • v x)-w x‖^2) ∂μ) ≤
      ENNReal.ofReal (1-s)*(ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal (‖u x-w x‖^2) ∂μ))+
      ENNReal.ofReal s*(ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal (‖v x-w x‖^2) ∂μ)) := by
  let U := fun x => ENNReal.ofReal (‖u x-w x‖^2)
  let V := fun x => ENNReal.ofReal (‖v x-w x‖^2)
  have hU : Measurable U := ((hu.sub hw).norm.pow_const 2).ennreal_ofReal
  have hV : Measurable V := ((hv.sub hw).norm.pow_const 2).ennreal_ofReal
  have hA : 0≤1-s := sub_nonneg.2 hs.2
  have hP (x : Euc d) : ((1-s) • u x+s • v x)-w x =
      (1-s) • (u x-w x)+s • (v x-w x) := by
    simp only [smul_sub,sub_smul,one_smul]
    abel
  have hLocal (x : Euc d) : ENNReal.ofReal (‖((1-s) • u x+s • v x)-w x‖^2)≤
      ENNReal.ofReal (1-s)*U x+ENNReal.ofReal s*V x := by
    rw [hP]
    refine (ENNReal.ofReal_le_ofReal (squared_norm_convex_real hs (u x-w x) (v x-w x))).trans_eq ?_
    unfold U V
    rw [ENNReal.ofReal_add (mul_nonneg hA (sq_nonneg _)) (mul_nonneg hs.1 (sq_nonneg _)),
      ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hs.1]
  calc
    _ ≤ ENNReal.ofReal t *
        (∫⁻ x, ENNReal.ofReal (1-s)*U x+ENNReal.ofReal s*V x ∂μ) :=
      mul_le_mul' le_rfl (lintegral_mono hLocal)
    _ = _ := by
      have hS : Measurable (fun x => ENNReal.ofReal (1-s)*U x) := measurable_const.mul hU
      rw [lintegral_add_left hS,lintegral_const_mul _ hU,lintegral_const_mul _ hV,mul_add]
      rw [mul_left_comm (ENNReal.ofReal t) (ENNReal.ofReal (1-s)),
        mul_left_comm (ENNReal.ofReal t) (ENNReal.ofReal s)]

end
end DiffusionLower.Revision20261203
