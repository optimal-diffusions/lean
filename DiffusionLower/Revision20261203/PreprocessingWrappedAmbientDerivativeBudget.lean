import DiffusionLower.Revision20261203.PreprocessingWrappedClippedError
import DiffusionLower.Revision20261203.PreprocessingWrappedWeightDerivatives

/-! Dimension-free algebra converting actual local label/payload
derivatives to the ambient normalized score. The two Euclidean projections
have norm at most one, and deleting terms is charged with their actual
value and gradient errors, before taking a log. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000
variable {r m : ℕ}

private def wrappedFirstProjection (r m : ℕ) : Euc (r+m) →L[ℝ] Euc r :=
  (ContinuousLinearMap.fst ℝ (Euc r) (Euc m)).comp (physicalBlockSplit r m).toContinuousLinearMap

private def wrappedSecondProjection (r m : ℕ) : Euc (r+m) →L[ℝ] Euc m :=
  (ContinuousLinearMap.snd ℝ (Euc r) (Euc m)).comp (physicalBlockSplit r m).toContinuousLinearMap

private theorem wrappedFirstProjection_norm (r m : ℕ) : ‖wrappedFirstProjection r m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have H := physicalBlockSplit_norm_sq (r:=r) (m:=m) x
  change ‖(physicalBlockSplit r m x).1‖^2≤‖x‖^2
  nlinarith only [H,sq_nonneg ‖(physicalBlockSplit r m x).2‖]

private theorem wrappedSecondProjection_norm (r m : ℕ) : ‖wrappedSecondProjection r m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have H := physicalBlockSplit_norm_sq (r:=r) (m:=m) x
  change ‖(physicalBlockSplit r m x).2‖^2≤‖x‖^2
  nlinarith only [H,sq_nonneg ‖(physicalBlockSplit r m x).1‖]

theorem wrapped_ambient_product_term_fderiv_bound
    (a : Euc r → ℝ) (D : Euc m → ℝ) (q : Euc (r+m))
    (ha : DifferentiableAt ℝ a (physicalBlockSplit r m q).1)
    (hD : DifferentiableAt ℝ D (physicalBlockSplit r m q).2) :
    let p := physicalBlockSplit r m q
    let G := fun q' : Euc (r+m) => a (physicalBlockSplit r m q').1*(D (physicalBlockSplit r m q').2-1)
    DifferentiableAt ℝ G q ∧ ‖fderiv ℝ G q‖ ≤
      |a p.1| *‖fderiv ℝ D p.2‖+|D p.2-1| *‖fderiv ℝ a p.1‖ := by
  intro p G
  let u := wrappedFirstProjection r m
  let v := wrappedSecondProjection r m
  have H₁ := ha.hasFDerivAt.comp q u.hasFDerivAt
  have H₂ := (hD.hasFDerivAt.comp q v.hasFDerivAt).sub_const (1:ℝ)
  have H : HasFDerivAt G
      ((a p.1) • ((fderiv ℝ D p.2).comp v) +
        (D p.2-1) • ((fderiv ℝ a p.1).comp u)) q := H₁.mul H₂
  refine ⟨H.differentiableAt,?_⟩
  rw [H.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hComp {n : ℕ} (L : Euc n →L[ℝ] ℝ) (P : Euc (r+m) →L[ℝ] Euc n)
      (hP : ‖P‖≤1) : ‖L.comp P‖≤‖L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
  exact add_le_add (mul_le_mul_of_nonneg_left (hComp _ _ (wrappedSecondProjection_norm r m))
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hComp _ _ (wrappedFirstProjection_norm r m)) (abs_nonneg _))

theorem wrapped_log_ratio_gradient_norm_le
    (G : Euc (r+m) → ℝ) (q : Euc (r+m)) (hG : DifferentiableAt ℝ G q) (hFloor : 1/2≤G q) :
    ‖gradient (fun z => log (G z)) q‖ ≤ 2*‖fderiv ℝ G q‖ := by
  have hp : 0<G q := by linarith
  unfold gradient
  rw [(hG.hasFDerivAt.log hp.ne').fderiv,(toDual ℝ (Euc (r+m))).symm.norm_map,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hp.le)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H := (inv_le_inv₀ hp (by norm_num : 0<(1/2:ℝ))).2 hFloor
  norm_num at H
  exact H

theorem wrapped_log_ratio_gradient_change
    (F G : Euc (r+m) → ℝ) (q : Euc (r+m))
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q)
    (hFloorF : 1/2≤F q) (hFloorG : 1/2≤G q) :
    ‖gradient (fun z => log (F z)) q-gradient (fun z => log (G z)) q‖ ≤
      2*‖fderiv ℝ F q-fderiv ℝ G q‖+4*|F q-G q| *‖fderiv ℝ G q‖ := by
  have hp : 0<F q := by linarith
  have hq : 0<G q := by linarith
  let A := fderiv ℝ F q
  let B := fderiv ℝ G q
  let a := (F q)⁻¹
  let b := (G q)⁻¹
  have ha : 0≤a := inv_nonneg.2 hp.le
  have ha' : a≤2 := by
    have H := (inv_le_inv₀ hp (by norm_num : 0<(1/2:ℝ))).2 hFloorF
    norm_num at H
    exact H
  have hb : |a-b|≤4*|F q-G q| := by
    have H : a-b=(G q-F q)/(F q*G q) := by
      unfold a b
      field_simp [hp.ne',hq.ne']
    rw [H,abs_div,abs_of_nonneg (mul_nonneg hp.le hq.le),abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hp hq)).2
    have hBig : 1≤4*(F q*G q) := by
      have H := mul_le_mul hFloorF hFloorG (by norm_num : 0≤(1/2:ℝ)) hp.le
      linarith only [H]
    nlinarith only [mul_le_mul_of_nonneg_right hBig (abs_nonneg (F q-G q))]
  unfold gradient
  rw [(hF.hasFDerivAt.log hp.ne').fderiv,(hG.hasFDerivAt.log hq.ne').fderiv,← map_sub,
    (toDual ℝ (Euc (r+m))).symm.norm_map]
  change ‖a • A-b • B‖≤2*‖A-B‖+4*|F q-G q| *‖B‖
  rw [show a • A-b • B = a • (A-B)+(a-b) • B by simp only [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]
  exact add_le_add (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end
end DiffusionLower.Revision20261203
