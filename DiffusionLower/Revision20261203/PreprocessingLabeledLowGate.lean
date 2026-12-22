import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientPrior
import DiffusionLower.Revision20261203.PreprocessingLabelNoise
import DiffusionLower.Dense.RevisedOracleEnergy

/-! The low-variance actual dense field: a correct single gate recovers
the existing payload field exactly. On all points, including mistakes,
its conditional-mean correction remains in the physical word ball. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

omit [Nonempty I] in
theorem isolatedLabel_dense_weight (c : I → Euc r) (z : Euc r) {i : I} {a t : ℝ}
    (ht : 0<t) (hS : ∀ j ≠ i, a≤‖c j-c i‖^2) (hi : isolatedLabel c z i) :
    1-denseLabelWeight c t z i ≤ Fintype.card I*Real.exp (-a/(4*t)) := by
  have H : 1+(t-1)=t := by ring
  have h := isolatedLabel_public_weight c z (t:=t-1) (by simpa only [H] using ht) hS hi
  unfold publicLabelWeight at h
  simpa only [H,denseLabelWeight] using h

theorem dense_conditional_center_label_error (c : I → Euc r) (z : Euc r) (i : I)
    (t R : ℝ) (_hR : 0≤R) (hC : ∀ j, ‖c j-c i‖≤R) :
    ‖(∑ j, denseLabelWeight c t z j • c j)-c i‖ ≤ R*(1-denseLabelWeight c t z i) := by
  classical
  let w := denseLabelWeight c t z
  have hMean : (∑ j, w j • c j)-c i=∑ j, w j • (c j-c i) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      show (∑ j, w j)=1 from sum_denseLabelWeight _ _ _,one_smul]
  rw [hMean,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [sub_self,smul_zero,add_zero]
  have hW (j : I) : 0≤w j := denseLabelWeight_nonneg c t z j
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖w j • (c j-c i)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, w j*R := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hW j)]
      exact mul_le_mul_of_nonneg_left (hC j) (hW j)
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      change ((∑ j, w j)-w i)*R=R*(1-w i)
      rw [show (∑ j, w j)=1 from sum_denseLabelWeight _ _ _,mul_comm]

omit [Nonempty I] in
theorem actualLabeledDenseApprox_good_gate (books : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w ≤ 1/2, ψ w=0) (hψ1 : ∀ w ≥ 3/4, ψ w=1)
    (t : ℝ) (z : Euc r) (x : Euc m) (j : I)
    (hζ : ζ t=1) (hj : 3/4≤denseLabelWeight c T z j) :
    (actualLabeledDenseApprox books c T β K E ψ ζ t z x).2 =
      Dense.Revised.oracle (books j) β K E t x := by
  classical
  unfold actualLabeledDenseApprox
  simp only [hζ,one_smul]
  rw [Finset.sum_eq_single j]
  · rw [hψ1 _ hj,one_smul]
    abel
  · intro i _ hne
    have h : denseLabelWeight c T z i ≤ 1/2 := by
      by_contra! H
      exact hne (denseLabelWeight_moreThanHalf_unique c T z H
        (lt_of_lt_of_le (by norm_num) hj))
    rw [hψ0 _ h,zero_smul]
  · simp

omit [Nonempty I] in
theorem actualLabeledDenseApprox_global_payload_radius (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T : ℝ) {β : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ : ∀ w, ψ w ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0<t) (hζ : ζ t ∈ Set.Icc (0:ℝ) 1)
    (z : Euc r) (x : Euc m) :
    ‖(actualLabeledDenseApprox books c T β K E ψ ζ t z x).2+t⁻¹ • x‖≤Real.sqrt m/t := by
  classical
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let b := exactScore (Cloud.Revised.reference m) t x
  let s := t⁻¹ • x
  have hbnd : ‖b+s‖≤Real.sqrt m/t := by
    unfold b s
    rw [Dense.PhysicalChannel.exactScore_eq _ (Cloud.Revised.memLp_reference hm) ht,
      ← smul_add,sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Dense.Revised.norm_referenceMean_le hm t x) (inv_nonneg.2 ht.le)
  by_cases h : ∃ j, 1/2<denseLabelWeight c T z j
  · obtain ⟨j,hj⟩ := h
    let u := Dense.Revised.oracle (books j) β K E t x
    let a := ζ t*ψ (denseLabelWeight c T z j)
    have ha0 : 0≤a := mul_nonneg hζ.1 (hψ _).1
    have ha1 : a≤1 := (mul_le_of_le_one_right hζ.1 (hψ _).2).trans hζ.2
    have hNorm : ‖u+s‖≤Real.sqrt m/t := dense_retained_score_centered_norm hm hM (books j) hb hb' ht K E x
    unfold actualLabeledDenseApprox
    simp only
    rw [Finset.sum_eq_single j]
    · change ‖b+ζ t • (ψ (denseLabelWeight c T z j) • (u-b))+s‖≤Real.sqrt m/t
      rw [smul_smul]
      have H : b+a • (u-b)+s=(1-a) • (b+s)+a • (u+s) := by
        simp only [smul_add,smul_sub,sub_smul,one_smul]
        abel
      change ‖b+a • (u-b)+s‖≤_
      rw [H]
      calc
        _ ≤ ‖(1-a) • (b+s)‖+‖a • (u+s)‖ := norm_add_le _ _
        _ ≤ (1-a)*(Real.sqrt m/t)+a*(Real.sqrt m/t) := by
          simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha0,
            abs_of_nonneg (sub_nonneg.2 ha1)]
          exact add_le_add (mul_le_mul_of_nonneg_left hbnd (sub_nonneg.2 ha1))
            (mul_le_mul_of_nonneg_left hNorm ha0)
        _ = _ := by ring
    · intro i _ hne
      have H : denseLabelWeight c T z i≤1/2 := by
        by_contra! hh
        exact hne (denseLabelWeight_moreThanHalf_unique c T z hh hj)
      rw [hψ0 _ H,zero_smul]
    · simp
  · have hZ (i : I) : ψ (denseLabelWeight c T z i)=0 := hψ0 _
      (le_of_not_gt (fun H => h ⟨i,H⟩))
    simpa only [actualLabeledDenseApprox,hZ,zero_smul,Finset.sum_const_zero,smul_zero,add_zero] using hbnd

end
end DiffusionLower.Revision20261203
