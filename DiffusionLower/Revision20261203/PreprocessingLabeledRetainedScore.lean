import DiffusionLower.Revision20261203.PreprocessingLabeledActualScore

/-! The exact normalized late-time bound on the true joint score,
uniformly in the number of independently retained books. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem retained_dense_ambient_late_score (hm : 0<m) (hM : 1≤M)
    (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    {β T t R : ℝ} (hb : 0≤β) (hb' : β≤1/2) (hT : 0<T) (htt : 2*T≤t)
    (hR : 0≤R) (hc : ∀ z i, ‖c i-∑ j, denseLabelWeight c t z j • c j‖≤R)
    (hA : MemLp id 2 (ambientLabeledReference c (Cloud.Revised.reference m)))
    (hB : MemLp id 2 (ambientLabeledDensePrior c books β))
    {E : ℝ≥0∞} (hE : E≠∞) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤E) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖exactScore (ambientLabeledDensePrior c books β) t x -
        exactScore (ambientLabeledReference c (Cloud.Revised.reference m)) t x‖^2)
      ∂smoothed (ambientLabeledDensePrior c books β) t) ≤
      2*(ENNReal.ofReal (R^2/t)*E+2*E) := by
  let μ := Cloud.Revised.reference m
  let ν := fun i => Dense.Revised.prior (books i) β
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  have hβ : β≤1 := by linarith
  have ht : 0<t := by linarith
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hβ
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hN (i : I) : MemLp id 2 (ν i) :=
    MemLp.of_bound (by fun_prop) _ (Dense.Revised.ae_norm_prior_le (books i) β)
  have hF (x : Euc m) (i : I) : 1/2≤nativeDensityRatio μ (ν i) t x := by
    unfold nativeDensityRatio
    change 1/2≤smoothedDensity (Dense.Revised.prior (books i) β) t x /
      smoothedDensity (Cloud.Revised.reference m) t x
    rw [Dense.Revised.smoothedDensity_prior hm (books i) hb hβ ht]
    have hpos := Dense.PhysicalChannel.smoothedDensity_pos μ ht x
    change 1/2≤Dense.Revised.likelihoodRatio (books i) β t x *
      smoothedDensity μ t x/smoothedDensity μ t x
    rw [mul_div_cancel_right₀ _ hpos.ne']
    exact Dense.Revised.half_le_likelihoodRatio hm (books i) hb hb' ht x
  have hTrue := actual_labeled_joint_highTime_true_score_bound c ν hν μ
    (Cloud.Revised.memLp_reference hm) hN hA hB hR ht hc hF
  let z := ENNReal.ofReal t
  let R₀ := ENNReal.ofReal ((R/t)^2)
  let R₁ := ENNReal.ofReal (R^2/t)
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  let H := fun i => nativeRatioEnergy μ (ν i) t
  let D := fun i => nativeDiffuseDirichlet μ (ν i) t
  have hB' (i : I) : H i≤E ∧ z*D i≤2*E :=
    retained_dense_book_H_D_high_time hm hM hb hβ (books i) hT htt hE (hKeep i)
  have hR₁ : z*R₀=R₁ := by
    change ENNReal.ofReal t * ENNReal.ofReal ((R/t)^2)=ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp [ht.ne']
  have hW : (Fintype.card I:ℝ≥0∞)≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  calc
    _ ≤ z*(W*∑ i, 2*(R₀*H i+D i)) := mul_le_mul' le_rfl hTrue
    _ = W*∑ i, 2*(R₁*H i+z*D i) := by
      rw [mul_left_comm,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm,mul_add,← mul_assoc,hR₁]
    _ ≤ W*∑ _ : I, 2*(R₁*E+2*E) := by
      refine mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => ?_))
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hB' i).1) (hB' i).2)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      unfold W
      rw [ENNReal.inv_mul_cancel hW (ENNReal.natCast_ne_top _),one_mul]

end
end DiffusionLower.Revision20261203
