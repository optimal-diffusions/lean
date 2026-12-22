import DiffusionLower.Revision20261203.PreprocessingSinePhysicalField
import DiffusionLower.Model.RevisedScoreDerivative
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Dimension-free operator covariance of the actual tilted Gaussian
posterior. Use directional variance instead of trace, which would lose
the dimension in the required spatial score modulus. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 850000
open SqrtDiffusion.Channel

variable {r : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior

theorem sine_posterior_domination {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y : Euc (r+1)) :
    Pst (physicalSinePrior h sg w) t y≤(3:ℝ≥0∞) • Pst (stdGaussian (Euc (r+1))) t y := by
  let G := stdGaussian (Euc (r+1))
  let P := physicalSinePrior h sg w
  let f := physicalSinePriorRatio h sg w
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg w
  have hf (x : Euc (r+1)) : f x∈Icc (1/2:ℝ) (3/2) := orthantSineRatio_interval hh _ _ _ _
  have ha : 1/2≤nativeDensityRatio G P t y :=
    (sineBridgeScalarRatio_eq_actual hh ht sg w y).symm ▸ sineBridgeScalarRatio_lower hh ht _ _ _ _
  have h0 : 0<nativeDensityRatio G P t y := (by norm_num : (0:ℝ)<1/2).trans_le ha
  rw [actual_posterior_ratio_measure G P f (physicalSinePriorRatio_measurable _ _ _)
    (fun x => (by norm_num : (0:ℝ)≤1/2).trans (hf x).1) rfl ht,
    ← withDensity_const]
  apply withDensity_mono
  filter_upwards [] with x
  rw [← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ h0).2
  linarith only [(hf x).2,ha]

theorem sine_reference_directional_second_moment {t : ℝ} (ht : 0<t)
    (y v : Euc (r+1)) :
    (∫ x, (inner ℝ v (x-(1/(1+t)) • y))^2 ∂Pst (stdGaussian (Euc (r+1))) t y) =
      (t/(1+t))*‖v‖^2 := by
  let B := stdGaussian (Euc (r+1))
  let a := 1/(1+t)
  let b := sqrt (t/(1+t))
  let L := innerSL ℝ v
  let f : Euc (r+1) → Euc (r+1) := fun g => a • y+b • g
  let q := fun x : Euc (r+1) => (L (x-a • y))^2
  have hf : Measurable f := by unfold f; fun_prop
  have hq : Measurable q := by unfold q; exact (L.continuous.measurable.comp (by fun_prop)).pow_const 2
  change (∫ x, q x ∂Pst B t y)=_
  rw [native_gaussian_reference_bridge ht]
  change (∫ x, q x ∂B.map f)=_
  rw [integral_map hf.aemeasurable hq.aestronglyMeasurable]
  have hEq (g : Euc (r+1)) : q (f g)=b^2*(L g)^2 := by
    unfold q f
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,mul_pow]
  simp_rw [hEq]
  rw [integral_const_mul]
  have hL : MemLp (fun x => L x) 2 B := L.comp_memLp' IsGaussian.memLp_two_id
  have hmean : (∫ x, L x ∂B)=0 := by
    have H := L.integral_comp_comm (show Integrable id B from IsGaussian.integrable_id)
    change (∫ x, L x ∂B)=L (∫ x, x ∂B) at H
    rw [H,integral_id_stdGaussian,map_zero]
  have H := variance_dual_stdGaussian L
  rw [variance_eq_sub hL] at H
  change (∫ x, (L x)^2 ∂B)-(∫ x, L x ∂B)^2=‖L‖^2 at H
  rw [hmean,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero] at H
  rw [H,innerSL_apply_norm]
  unfold b
  rw [sq_sqrt (by positivity)]

theorem sine_posterior_directional_variance {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y v : Euc (r+1)) :
    variance (innerSL ℝ v) (Pst (physicalSinePrior h sg w) t y)≤
      3*(t/(1+t))*‖v‖^2 := by
  let G := stdGaussian (Euc (r+1))
  let P := physicalSinePrior h sg w
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg w
  let Q := Pst P t y
  let R := Pst G t y
  let _ : IsProbabilityMeasure Q := Dense.PhysicalChannel.isProbabilityMeasure_posterior P t y
  let _ : IsProbabilityMeasure R := Dense.PhysicalChannel.isProbabilityMeasure_posterior G t y
  let L := innerSL ℝ v
  let c := (1/(1+t)) • y
  let f : Euc (r+1) → ℝ := fun x => L (x-c)
  let a := (sqrt t)⁻¹
  let u := log a
  let z := a • y
  have hp : MemLp id 2 Q := by
    change MemLp id 2 (Pst P t y)
    rw [← channelPosterior_eq_physical P ht y]
    exact memLp_posterior P u z (physicalSinePrior_memLp hh sg w)
  have hr : MemLp id 2 R := by
    change MemLp id 2 (Pst G t y)
    rw [← channelPosterior_eq_physical G ht y]
    exact memLp_posterior G u z IsGaussian.memLp_two_id
  have hF (x : Euc (r+1)) : f x=L x-L c := by unfold f; rw [map_sub]
  have hFQ : MemLp f 2 Q := by
    rw [show f=(fun x => L x-L c) from funext hF]
    exact (L.comp_memLp' hp).sub (memLp_const _)
  have hFR : MemLp f 2 R := by
    rw [show f=(fun x => L x-L c) from funext hF]
    exact (L.comp_memLp' hr).sub (memLp_const _)
  have hShift : variance L Q=variance f Q := by
    rw [show f=(fun x => L x-L c) from funext hF]
    symm
    exact variance_sub_const (L.continuous.aestronglyMeasurable) _
  have hVar : variance L Q≤∫ x, (f x)^2 ∂Q := by
    rw [hShift,variance_eq_sub hFQ]
    exact sub_le_self _ (sq_nonneg _)
  have hDom : Q≤(3:ℝ≥0∞) • R := sine_posterior_domination hh ht sg w y
  refine hVar.trans ?_
  have hM := integral_mono_measure hDom
    (Filter.Eventually.of_forall (fun x => sq_nonneg (f x))) (hFR.integrable_sq.smul_measure (by norm_num))
  refine hM.trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofNat,smul_eq_mul]
  change 3*(∫ x, (inner ℝ v (x-(1/(1+t)) • y))^2 ∂R)=_
  rw [sine_reference_directional_second_moment ht]
  ring

theorem sineCovariance_norm_le {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y : Euc (r+1)) :
    let _ : IsProbabilityMeasure (physicalSinePrior h sg w) := physicalSinePrior_probability hh sg w
    ‖physicalCovariance (physicalSinePrior h sg w) t y‖≤3/(1+t) := by
  intro hPr
  let P := physicalSinePrior h sg w
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg w
  let μ := Pst P t y
  let _ : IsProbabilityMeasure μ := Dense.PhysicalChannel.isProbabilityMeasure_posterior P t y
  let a := (sqrt t)⁻¹
  let u := log a
  let z := a • y
  let T := posteriorCovariance P u z
  have ha : 0<a := inv_pos.mpr (sqrt_pos.2 ht)
  have hμ : posterior P u z=μ := channelPosterior_eq_physical P ht y
  have hP := physicalSinePrior_memLp hh sg w
  have hp : MemLp id 2 μ := by rw [← hμ]; exact memLp_posterior P u z hP
  have hSym : T.IsSymmetric := fun _ _ => posteriorCovariance_symmetric P u z _ _
  change ‖T‖≤_
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  refine ciSup_le fun v => ?_
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div,abs_sq]
  have hN := posteriorCovariance_nonneg P u z v
  change |inner ℝ (T v) v|/‖v‖^2≤_
  rw [abs_of_nonneg hN]
  by_cases hv : v=0
  · rw [hv, norm_zero,zero_pow (by norm_num : 2≠0),div_zero]
    positivity
  apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hv))).2
  let L := innerSL ℝ v
  have eMean : inner ℝ v (posteriorMean P u z)=∫ x, a*L x ∂μ := by
    rw [posteriorMean_eq_smul_integral,exp_log ha,hμ,real_inner_smul_right,integral_const_mul]
    congr 1
    exact (L.integral_comp_comm (hp.integrable (by norm_num))).symm
  have he : inner ℝ (T v) v=variance (fun x => a*L x) μ := by
    rw [posteriorCovariance_inner_eq_integral P u z hP,exp_log ha,hμ,variance_eq_integral (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [inner_sub_right,real_inner_smul_right,eMean,pow_two]
    rfl
  rw [he,variance_const_mul]
  have hv := mul_le_mul_of_nonneg_left (sine_posterior_directional_variance hh ht sg w y v) (sq_nonneg a)
  have H : a^2=1/t := by unfold a; rw [inv_pow,sq_sqrt ht.le,one_div]
  rw [H] at hv
  have hScale : (1/t)*(3*(t/(1+t))*‖v‖^2)=(3/(1+t))*‖v‖^2 := by
    field_simp [ht.ne',show (1+t:ℝ)≠0 by positivity]
  rw [H]
  exact hv.trans_eq hScale

theorem sine_exactPhysicalScore_spatial_uniform {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y y' : Euc (r+1)) :
    ‖exactScore (physicalSinePrior h sg w) t y-exactScore (physicalSinePrior h sg w) t y'‖≤
      (4/t)*‖y-y'‖ := by
  let P := physicalSinePrior h sg w
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg w
  have hP := physicalSinePrior_memLp hh sg w
  apply (convex_univ : Convex ℝ (univ : Set (Euc (r+1)))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_exactPhysicalScore P hP ht z).differentiableAt) _ (mem_univ _) (mem_univ _)
  intro z _
  rw [(hasFDerivAt_exactPhysicalScore P hP ht z).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
  calc
    _ ≤ t⁻¹*(‖physicalCovariance P t z‖+‖ContinuousLinearMap.id ℝ (Euc (r+1))‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 ht.le)
    _ ≤ t⁻¹*(3/1+1) := by
      exact mul_le_mul_of_nonneg_left (add_le_add ((sineCovariance_norm_le hh ht sg w z).trans
        (div_le_div_of_nonneg_left (by norm_num) zero_lt_one (by linarith))) ContinuousLinearMap.norm_id_le)
        (inv_nonneg.2 ht.le)
    _ = _ := by ring

end
end DiffusionLower.Revision20261203
