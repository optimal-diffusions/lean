import DiffusionLower.Revision20261203.PreprocessingLabeledSpatialGateLip
import DiffusionLower.Dense.RevisedSpatialRegularity

/-! Quantitative source-field regularity. Payload displacement changes
only a convex combination of a public field and one original book;
label displacement compares at most two nonzero bounded corrections. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

omit [Fintype I] [Nonempty I] in
theorem physical_dense_reference_centered_norm (hm : 0<m)
    {t : ℝ} (ht : 0<t) (x : Euc m) :
    ‖exactScore (Cloud.Revised.reference m) t x+t⁻¹ • x‖≤Real.sqrt m/t := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  rw [Dense.PhysicalChannel.exactScore_eq _ (Cloud.Revised.memLp_reference hm) ht,
    ← smul_add,sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Dense.Revised.norm_referenceMean_le hm t x) (inv_nonneg.2 ht.le)

omit [Fintype I] [Nonempty I] in
theorem physical_dense_book_correction_bound (hm : 0<m) (hM : 1≤M) (C : Dense.Revised.Book m M)
    {β t : ℝ} (hb : 0≤β) (hb' : β≤1/2) (ht : 0<t) (K E : ℝ) (x : Euc m) :
    ‖Dense.Revised.oracle C β K E t x-exactScore (Cloud.Revised.reference m) t x‖≤2*Real.sqrt m/t := by
  rw [← add_sub_add_right_eq_sub _ _ (t⁻¹ • x)]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ Real.sqrt m/t+Real.sqrt m/t := add_le_add
      (dense_retained_score_centered_norm hm hM C hb hb' ht K E x)
      (physical_dense_reference_centered_norm hm ht x)
    _ = _ := by ring

omit [Nonempty I] in
theorem actual_labeled_payload_spatial_x (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T : ℝ)
    {β K t E : ℝ} (hb : 0≤β) (hb' : β≤1/2) (hK : 0<K) (ht : 0<t)
    (ψ ζ : ℝ → ℝ) (hψ0 : ∀ w≤1/2, ψ w=0) (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1)
    (hζ : ζ t∈Icc (0:ℝ) 1) (z : Euc r) (x x' : Euc m) :
    ‖(actualLabeledDenseApprox books c T β K E ψ ζ t z x).2-
      (actualLabeledDenseApprox books c T β K E ψ ζ t z x').2‖≤
      (t⁻¹+(4+Dense.Revised.correctionDerivativeConstant)*m/t^2)*‖x-x'‖ := by
  classical
  let μ := Cloud.Revised.reference m
  let _ : IsProbabilityMeasure μ := Cloud.Revised.isProbabilityMeasure_reference hm
  let W := denseLabelWeight c T z
  let b := exactScore μ t
  let L := t⁻¹+(4+Dense.Revised.correctionDerivativeConstant)*m/t^2
  have hbL : ‖b x-b x'‖≤L*‖x-x'‖ := by
    have H := norm_sub_exactPhysicalScore_le μ (Real.sqrt_nonneg m) ht
      (Cloud.Revised.ae_norm_reference_le m) x x'
    rw [Real.sq_sqrt (by positivity : (0:ℝ)≤m)] at H
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold L
    have hC := Dense.Revised.correctionDerivativeConstant_pos.le
    have hBd : 4*(m:ℝ) ≤ (4+Dense.Revised.correctionDerivativeConstant)*m := by
      nlinarith only [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) m)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hBd (sq_nonneg _))
  by_cases hz : ∃ i, 1/2<W i
  · obtain ⟨j,hj⟩ := hz
    let a := ζ t*ψ (W j)
    let u := Dense.Revised.oracle (books j) β K E t
    have ha0 : 0≤a := mul_nonneg hζ.1 (hψ _).1
    have ha1 : a≤1 := (mul_le_of_le_one_right hζ.1 (hψ _).2).trans hζ.2
    have h : (fun y => (actualLabeledDenseApprox books c T β K E ψ ζ t z y).2)=
        fun y => (1-a) • b y+a • u y := by
      funext y
      change b y+ζ t • ∑ i, ψ (W i) • (Dense.Revised.oracle (books i) β K E t y-b y)=_
      rw [Finset.sum_eq_single j]
      · simp only [smul_smul,smul_sub,sub_smul,one_smul,a,u]
        abel
      · intro i _ hne
        have H : W i≤1/2 := by
          by_contra! H
          exact hne (denseLabelWeight_moreThanHalf_unique c T z H hj)
        rw [hψ0 _ H,zero_smul]
      · simp
    change ‖(fun y => (actualLabeledDenseApprox books c T β K E ψ ζ t z y).2) x-
      (fun y => (actualLabeledDenseApprox books c T β K E ψ ζ t z y).2) x'‖≤_
    rw [h]
    have hLin : (1-a) • b x+a • u x-((1-a) • b x'+a • u x') =
        (1-a) • (b x-b x')+a • (u x-u x') := by simp only [smul_sub]; abel
    rw [hLin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 ha1),abs_of_nonneg ha0]
    calc
      _ ≤ (1-a)*(L*‖x-x'‖)+a*(L*‖x-x'‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hbL (sub_nonneg.2 ha1))
          (mul_le_mul_of_nonneg_left (Dense.Revised.norm_sub_oracle_le hm hM (books j) hb hb' hK ht E x x') ha0)
      _ = _ := by unfold L; ring
  · have hZero (i : I) : ψ (W i)=0 := hψ0 _ (le_of_not_gt (fun H => hz ⟨i,H⟩))
    unfold W at hZero
    simpa only [actualLabeledDenseApprox,hZero,zero_smul,smul_zero,Finset.sum_const_zero,add_zero] using hbL

theorem actual_labeled_payload_spatial_z (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K t E R L : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hT : 0<T) (ht : 0<t) (hR : 0≤R)
    (hC : ∀ i j, ‖c i-c j‖≤R) (hL : 0≤L) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψL : ∀ a b, |ψ a-ψ b|≤L*|a-b|)
    (hζ : ζ t∈Icc (0:ℝ) 1) (z z' : Euc r) (x : Euc m) :
    ‖(actualLabeledDenseApprox books c T β K E ψ ζ t z x).2-
      (actualLabeledDenseApprox books c T β K E ψ ζ t z' x).2‖≤
      2*(L*(R/T))*(2*Real.sqrt m/t)*‖z-z'‖ := by
  let A := fun i y => ψ (denseLabelWeight c T y i)
  let b := exactScore (Cloud.Revised.reference m) t x
  let u := fun i => Dense.Revised.oracle (books i) β K E t x-b
  have hU (y i j) (hi : A i y≠0) (hj : A j y≠0) : i=j := by
    have hW (i : I) (h : A i y≠0) : 1/2<denseLabelWeight c T y i := by
      by_contra! H
      exact h (hψ0 _ H)
    exact denseLabelWeight_moreThanHalf_unique c T y (hW i hi) (hW j hj)
  have hA (i y y') : |A i y-A i y'|≤(L*(R/T))*‖y-y'‖ := by
    refine (hψL _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (denseLabelWeight_norm_sub_le c i y y' hT hR (fun j => hC j i)) hL
  have hSum := two_cell_gate_sum_lipschitz A u (mul_nonneg hL (div_nonneg hR hT.le))
    (by positivity : 0≤2*Real.sqrt m/t) hU hA
    (fun i => physical_dense_book_correction_bound hm hM (books i) hb hb' ht K E x) z z'
  change ‖b+ζ t • (∑ i, A i z • u i)-(b+ζ t • ∑ i, A i z' • u i)‖≤_
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hζ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hζ.2).trans hSum

end
end DiffusionLower.Revision20261203
