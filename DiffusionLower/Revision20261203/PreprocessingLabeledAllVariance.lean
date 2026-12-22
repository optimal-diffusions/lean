import DiffusionLower.Revision20261203.PreprocessingLabeledJointLowScore
import DiffusionLower.Revision20261203.PreprocessingLabeledRetainedScore
import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientMoment
import DiffusionLower.Revision20261203.PreprocessingLabeledOverlap

/-! The complete all-variance marginal score comparison of (3.16)
in raw physical units. Exponents, geometry and retention are explicit
parameters. This file is not itself the conditioning/query lower bound. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def labeledEarlyUniformError (m L : ℕ) (a R T E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R^2)*
    (ENNReal.ofReal (((L:ℝ)*Real.exp (-a/(16*T)))^2)+
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(128*T))))+
    ENNReal.ofReal (2*E)+ENNReal.ofReal (4*m)*
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(128*T)))

omit [Fintype I] [Nonempty I] in
theorem labeledVariance_low_uniform (m L : ℕ) {a R T E t : ℝ}
    (ha : 0<a) (ht : 1≤t) (_hT : 0<T) (hUpper : t≤4*T) :
    labeledLowVarianceError m L a R t E≤labeledEarlyUniformError m L a R T E := by
  unfold labeledLowVarianceError labeledEarlyUniformError
  have h1 : (L:ℝ)*Real.exp (-a/(4*t))≤(L:ℝ)*Real.exp (-a/(16*T)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
  have h2 : (L:ℝ)*Real.exp (-a/(32*t))≤(L:ℝ)*Real.exp (-a/(128*T)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
  have hD0 : R^2/t≤R^2 := div_le_self (sq_nonneg _) ht
  have hD1 : (4*(m:ℝ))/t≤4*m := div_le_self (by positivity) ht
  exact add_le_add (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hD0)
      (add_le_add (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) (by positivity)).2 h1))
        (ENNReal.ofReal_le_ofReal h2))) le_rfl)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hD1) (ENNReal.ofReal_le_ofReal h2))

theorem actual_labeled_all_variance_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r)
    {T β K E a R C : ℝ}
    (hβ0 : 0≤β) (hβ1 : β≤1/2) (hK : 0<K) (hE : 0<E)
    (hT : 0<T) (ha : 0<a) (hR : 0≤R) (hC0 : 0≤C)
    (hC : ∀ i, ‖c i‖≤C) (hDiameter : ∀ i j, ‖c i-c j‖≤R)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (ψ ζ : ℝ → ℝ) (hψm : Measurable ψ) (hζm : Measurable ζ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1) (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1)
    (hζ : ∀ t, ζ t∈Icc (0:ℝ) 1) (hζ1 : ∀ t≤2*T, ζ t=1) (hζ0 : ∀ t≥4*T, ζ t=0)
    {H : ℝ≥0∞} (hH : H≠∞) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤H)
    {t : ℝ} (ht : 1≤t) :
    ENNReal.ofReal t *
      (∫⁻ y, ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
          exactScore (ambientLabeledDensePrior c books β) t y‖^2)
        ∂smoothed (ambientLabeledDensePrior c books β) t) ≤
      max (labeledEarlyUniformError m (Fintype.card I) a R T E)
        (2*(ENNReal.ofReal (R^2/(2*T))*H+2*H)) := by
  let A := ambientLabeledReference c (Cloud.Revised.reference m)
  let B := ambientLabeledDensePrior c books β
  let P := smoothed B t
  let s₀ := exactScore A t
  let s₁ := actualLabeledDenseField books c T β K E ψ (fun _ => 1) t
  let b := exactScore B t
  let Δ₀ := 2*(ENNReal.ofReal (R^2/(2*T))*H+2*H)
  let Δ₁ := labeledEarlyUniformError m (Fintype.card I) a R T E
  let Δ := max Δ₁ Δ₀
  let f := fun (s : Euc (r+m) → Euc (r+m)) =>
    ENNReal.ofReal t*(∫⁻ y, ENNReal.ofReal (‖s y-b y‖^2) ∂P)
  have hβ : β≤1 := by linarith
  have ht0 : 0<t := by linarith
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let _ : IsProbabilityMeasure A := ambientLabeledReference_probability c (Cloud.Revised.reference m)
  let _ : IsProbabilityMeasure B := ambientLabeledPrior_probability c (fun i => Dense.Revised.prior (books i) β)
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hβ0 hβ)
  have hA : MemLp id 2 A := MemLp.of_bound (by fun_prop) _
    (ambientLabeledReference_norm_support c (Cloud.Revised.reference m) hC0
      (Real.sqrt_nonneg m) hC (Cloud.Revised.ae_norm_reference_le m))
  have hB : MemLp id 2 B :=
    (actualLabeledDensePrior_second_moment_le c books hm hM hC0 hC hβ0 hβ).1
  have h1 : t≤4*T → f s₁≤Δ₁ := by
    intro h
    exact (actual_labeled_low_joint_score_bound hm hM books c hβ0 hβ1 hK hE ht hT ha hR ψ
      (fun _ => 1) hψ0 hψ1 hψ rfl hψm measurable_const hSmall hDiameter hSep).trans
      (labeledVariance_low_uniform m (Fintype.card I) ha ht hT h)
  have h0 : 2*T≤t → f s₀≤Δ₀ := by
    intro h
    have hc (z : Euc r) (i : I) : ‖c i-∑ j, denseLabelWeight c t z j • c j‖≤R := by
      rw [norm_sub_rev]
      exact (dense_conditional_center_label_error c z i t R hR (fun j => hDiameter j i)).trans
        (mul_le_of_le_one_right hR (by linarith [denseLabelWeight_nonneg c t z i]))
    unfold f
    simp_rw [norm_sub_rev (s₀ _) (b _)]
    refine (retained_dense_ambient_late_score hm hM c books hβ0 hβ1 hT h hR hc hA hB hH hKeep).trans ?_
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h)) le_rfl) le_rfl)
  change f (actualLabeledDenseField books c T β K E ψ ζ t)≤Δ
  have hMix : actualLabeledDenseField books c T β K E ψ ζ t =
      fun y => (1-ζ t) • s₀ y+ζ t • s₁ y :=
    funext (actual_labeled_field_convex_overlap hm books c T β K E ψ ζ ht0)
  rw [hMix]
  by_cases hEarly : t≤2*T
  · simp only [hζ1 t hEarly,sub_self,zero_smul,one_smul,zero_add]
    exact (h1 (by linarith)).trans (le_max_left _ _)
  by_cases hLate : 4*T≤t
  · simp only [hζ0 t hLate,sub_zero,one_smul,zero_smul,add_zero]
    exact (h0 (by linarith)).trans (le_max_right _ _)
  have h0m : Measurable s₀ := nativeScore_measurable A hA ht0
  have hmB : Measurable b := nativeScore_measurable B hB ht0
  have h1m : Measurable s₁ := by
    have H' : s₁=fun y => actualLabeledDenseBorel books c T β K E ψ (fun _ => 1) (t,y) :=
      funext (fun y => (actualLabeledDenseBorel_eq_at hm books c T β K E ψ (fun _ => 1) ht0 y).symm)
    rw [H']
    exact (actualLabeledDenseBorel_measurable hm hM books c T hβ0 hβ1 K E ψ (fun _ => 1)
      hψm measurable_const).comp (measurable_const.prodMk measurable_id)
  have _ : Measurable ζ := hζm
  refine (actual_convex_score_risk ht0.le (hζ t) P s₀ s₁ b h0m h1m hmB).trans ?_
  change ENNReal.ofReal (1-ζ t)*f s₀+ENNReal.ofReal (ζ t)*f s₁≤Δ
  refine (add_le_add (mul_le_mul' le_rfl ((h0 (le_of_not_ge hEarly)).trans (le_max_right Δ₁ Δ₀)))
    (mul_le_mul' le_rfl ((h1 (le_of_not_ge hLate)).trans (le_max_left Δ₁ Δ₀)))).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add (sub_nonneg.2 (hζ t).2) (hζ t).1,
    sub_add_cancel,ENNReal.ofReal_one,one_mul]

end
end DiffusionLower.Revision20261203
