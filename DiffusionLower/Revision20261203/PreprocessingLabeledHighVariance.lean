import DiffusionLower.Cloud.RevisedPosterior
import DiffusionLower.Dense.PhysicalChannel
import DiffusionLower.Ambiguity.MixtureDensity
import DiffusionLower.Ambiguity.RevisedGaussianShiftEnergy
import DiffusionLower.Revision20261203.PreprocessingWrappedGaussian

/-! Actual high-variance supplier for the labeled dense construction.
The symmetric truncated-Gaussian reference dominates a known Gaussian,
and the shifted-kernel square is itself exactly a shifted Gaussian. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}

theorem revisedReference_map_neg :
    (Cloud.Revised.reference m).map (fun x : Euc m => -x)=Cloud.Revised.reference m := by
  let ν := stdGaussian (Euc m)
  let f := fun x : Euc m => -x
  have hf : Measurable f := by unfold f; fun_prop
  have hG : ν.map f=ν :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ : Euc m ≃ₗᵢ[ℝ] Euc m)
  have hBall : f ⁻¹' Cloud.Revised.publicBall m=Cloud.Revised.publicBall m := by
    ext x
    simp [f,Cloud.Revised.publicBall,Metric.mem_closedBall,dist_zero_right]
  ext E hE
  rw [Measure.map_apply hf hE,Cloud.Revised.reference_apply,Cloud.Revised.reference_apply]
  congr 1
  change ν (Cloud.Revised.publicBall m ∩ f ⁻¹' E)=ν (Cloud.Revised.publicBall m ∩ E)
  rw [← hBall,← preimage_inter,← Measure.map_apply hf ((Cloud.Revised.measurableSet_publicBall m).inter hE),
    hG,hBall]

private theorem kernel_shift_even_lower {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    2*(gaussianKernel m t x*Real.exp (-‖y‖^2/(2*t))) ≤
      gaussianKernel m t (x-y)+gaussianKernel m t (x+y) := by
  let p := (2*Real.pi*t)^(-(m:ℝ)/2)
  let a := -‖x‖^2/(2*t) - ‖y‖^2/(2*t)
  let b := ⟪x,y⟫/t
  have hNeg : -‖x-y‖^2/(2*t)=a+b := by
    rw [norm_sub_sq_real]
    unfold a b
    ring
  have hPos : -‖x+y‖^2/(2*t)=a-b := by
    rw [norm_add_sq_real]
    unfold a b
    ring
  have hExp : 2 ≤ Real.exp b+Real.exp (-b) := by linarith [Real.add_one_le_exp b,Real.add_one_le_exp (-b)]
  unfold gaussianKernel
  change 2*(p*Real.exp (-‖x‖^2/(2*t))*Real.exp (-‖y‖^2/(2*t))) ≤
    p*Real.exp (-‖x-y‖^2/(2*t))+p*Real.exp (-‖x+y‖^2/(2*t))
  rw [hNeg,hPos,Real.exp_add,sub_eq_add_neg a b,Real.exp_add, mul_assoc p,← Real.exp_add]
  have ha : -‖x‖^2/(2*t)+ -‖y‖^2/(2*t)=a := by unfold a; ring
  rw [ha]
  calc
    _ = (p*Real.exp a)*2 := by ring
    _ ≤ (p*Real.exp a)*(Real.exp b+Real.exp (-b)) :=
      mul_le_mul_of_nonneg_left hExp (by unfold p; positivity)
    _ = _ := by ring

theorem labeled_public_density_gaussian_lower (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) :
    Real.exp (-(m:ℝ)/(2*t))*gaussianKernel m t x ≤
      smoothedDensity (Cloud.Revised.reference m) t x := by
  let ν := Cloud.Revised.reference m
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  have hI₁ := Dense.PhysicalChannel.integrable_gaussianKernel ν ht x
  have hI₂ : Integrable (fun y : Euc m => gaussianKernel m t (x+y)) ν := by
    have hmap : ν.map (fun y : Euc m => -y)=ν := revisedReference_map_neg
    have H := hmap ▸ hI₁
    exact (H.comp_measurable (by fun_prop : Measurable (fun y : Euc m => -y))).congr
      (Filter.Eventually.of_forall (fun y => by simp [sub_neg_eq_add]))
  have hEven : (∫ y, gaussianKernel m t (x+y) ∂ν) =
      smoothedDensity ν t x := by
    have hmap : ν.map (fun y : Euc m => -y)=ν := revisedReference_map_neg
    unfold smoothedDensity
    conv_rhs => rw [← hmap,integral_map (by fun_prop)
      ((Measurable.aestronglyMeasurable (by unfold gaussianKernel; fun_prop)))]
    simp [sub_neg_eq_add]
  have h₁ : (∫ _ : Euc m, 2*(gaussianKernel m t x*Real.exp (-(m:ℝ)/(2*t))) ∂ν) ≤
      ∫ y, gaussianKernel m t (x-y)+gaussianKernel m t (x+y) ∂ν := by
    apply integral_mono_ae (integrable_const _) (hI₁.add hI₂)
    filter_upwards [Cloud.Revised.ae_norm_reference_le m] with y hy
    have hY : ‖y‖^2 ≤ (m:ℝ) := by
      have H := pow_le_pow_left₀ (norm_nonneg _) hy 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at H
    have he : Real.exp (-(m:ℝ)/(2*t)) ≤ Real.exp (-‖y‖^2/(2*t)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg hY) (by positivity))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by unfold gaussianKernel; positivity))
      (by norm_num)).trans (kernel_shift_even_lower ht x y)
  rw [integral_const,integral_add hI₁ hI₂,hEven] at h₁
  change ν.real univ • (2*(gaussianKernel m t x*Real.exp (-(m:ℝ)/(2*t)))) ≤
    smoothedDensity ν t x+smoothedDensity ν t x at h₁
  rw [probReal_univ,one_smul,← two_mul] at h₁
  exact (mul_comm _ _).le.trans (le_of_mul_le_mul_left h₁ (by norm_num))

theorem shifted_gaussian_kernel_square {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    (gaussianKernel m t (x-y))^2 =
      gaussianKernel m t x*gaussianKernel m t (x-(2:ℝ) • y)*Real.exp (‖y‖^2/t) := by
  have H := Ambiguity.Revised.gaussianKernel_square_div ht (0 : Euc m) y x
  rw [sub_zero,sub_zero,← two_smul ℝ y] at H
  have h := (div_eq_iff (gaussianKernel_pos ht x).ne').mp H
  rw [h]
  ac_rfl

theorem labeled_single_word_relative_energy (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (y : Euc m) (hy : ‖y‖ ≤ Real.sqrt m) :
    (∫⁻ x, ENNReal.ofReal ((gaussianKernel m t (x-y))^2 /
      smoothedDensity (Cloud.Revised.reference m) t x)) ≤
      ENNReal.ofReal (Real.exp (3*(m:ℝ)/(2*t))) := by
  let P := Cloud.Revised.reference m
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let q := fun x : Euc m => ENNReal.ofReal (gaussianKernel m t (x-(2:ℝ) • y))
  have hq : Measurable q := by unfold q gaussianKernel; fun_prop
  have hqOne : (∫⁻ x, q x)=1 := by
    let Q := smoothed (Measure.dirac ((2:ℝ) • y)) t
    let _ := isProbabilityMeasure_smoothed (Measure.dirac ((2:ℝ) • y)) t
    have H : Q univ=1 := measure_univ
    change (smoothed (Measure.dirac ((2:ℝ) • y)) t) univ=1 at H
    rw [Ambiguity.smoothed_dirac_eq_withDensity ht,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at H
    exact H
  let C := Real.exp (3*(m:ℝ)/(2*t))
  have hY : ‖y‖^2 ≤ (m:ℝ) := by
    have H := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at H
  have hPt (x : Euc m) : (gaussianKernel m t (x-y))^2/smoothedDensity P t x ≤
      C*gaussianKernel m t (x-(2:ℝ) • y) := by
    have hBase : 0 < gaussianKernel m t x := by unfold gaussianKernel; positivity
    have hShift : 0 ≤ gaussianKernel m t (x-(2:ℝ) • y) := by unfold gaussianKernel; positivity
    have hDen := labeled_public_density_gaussian_lower hm ht x
    have hgt : 0 < smoothedDensity P t x := Dense.PhysicalChannel.smoothedDensity_pos P ht x
    have hRate : Real.exp (‖y‖^2/t) ≤ C*Real.exp (-(m:ℝ)/(2*t)) := by
      unfold C
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      apply (div_le_iff₀ ht).2
      field_simp
      nlinarith
    apply (div_le_iff₀ hgt).2
    rw [shifted_gaussian_kernel_square ht]
    calc
      _ ≤ (gaussianKernel m t x*gaussianKernel m t (x-(2:ℝ) • y))*
          (C*Real.exp (-(m:ℝ)/(2*t))) :=
        mul_le_mul_of_nonneg_left hRate (mul_nonneg hBase.le hShift)
      _ = (C*gaussianKernel m t (x-(2:ℝ) • y))*
          (Real.exp (-(m:ℝ)/(2*t))*gaussianKernel m t x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDen (mul_nonneg (Real.exp_nonneg _) hShift)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C*q x := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal _ ≤ ENNReal.ofReal C * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hPt x)
    _ = _ := by rw [lintegral_const_mul _ hq,hqOne,mul_one]

def labeledIntermediateGaussianBridge (m : ℕ) (T t : ℝ) (x : Euc m) : Measure (Euc m) :=
  ((Cloud.Revised.posterior m t x).prod (stdGaussian (Euc m))).map
    (fun p => (T/t) • x+((t-T)/t) • p.1+Real.sqrt (T*(t-T)/t) • p.2)

/-- An explicit refactoring of the high-time reference covariance
bound: use the existing truncated posterior and add an independent
Gaussian bridge, rather than assuming a new Brascamp--Lieb theorem for
the already-smoothed reference. -/
theorem labeledIntermediateGaussianBridge_directional_covariance (hm : 1 ≤ m)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T < t) (x v : Euc m) :
    variance (fun y => ⟪v,y⟫) (labeledIntermediateGaussianBridge m T t x) ≤ (t-T)*‖v‖^2 := by
  have ht0 : 0 < t := hT.trans_lt ht
  let ρ := Cloud.Revised.posterior m t x
  let G := stdGaussian (Euc m)
  let _ := Cloud.Revised.isProbabilityMeasure_posterior ht0 hm x
  let c := (T/t)*⟪v,x⟫
  let a := (t-T)/t
  let b := Real.sqrt (T*(t-T)/t)
  let L := innerSL ℝ v
  let w : Euc m × Euc m → Euc m := fun p => (T/t) • x+a • p.1+b • p.2
  have hw : Measurable w := by unfold w; fun_prop
  have hL : Measurable (fun y : Euc m => ⟪v,y⟫) := L.continuous.measurable
  have hRow : (fun y : Euc m => ⟪v,y⟫) ∘ w = fun p => c+(a*L p.1+b*L p.2) := by
    funext p
    unfold w c L
    simp only [Function.comp_apply,inner_add_right,real_inner_smul_right,innerSL_apply_apply]
    ring
  let _ := Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hAC : ρ ≪ Cloud.Revised.reference m := by
    change Cloud.Revised.posterior m t x ≪ Cloud.Revised.reference m
    rw [← Cloud.Revised.physicalPosterior_eq_posterior ht0]
    exact Dense.PhysicalChannel.posterior_absolutelyContinuous _ _ _
  have hLρ : MemLp L 2 ρ := by
    have hh := hAC.ae_le (Cloud.Revised.ae_norm_reference_le m)
    refine MemLp.of_bound L.continuous.measurable.aestronglyMeasurable (‖v‖*Real.sqrt m) ?_
    filter_upwards [hh] with y hy
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hLG : MemLp L 2 G := by
    have HI : MemLp id 2 G := IsGaussian.memLp_two_id
    apply (HI.norm.const_mul ‖v‖).mono' L.continuous.measurable.aestronglyMeasurable
    filter_upwards [] with y
    exact norm_inner_le_norm v y
  have hV := Cloud.Revised.covariance_le_posterior hm ht0 x v
  have hG : variance L G=‖v‖^2 := by
    change variance (toDual ℝ (Euc m) v) (stdGaussian (Euc m))=_
    rw [variance_dual_stdGaussian]
    exact congrArg (·^2) ((toDual ℝ (Euc m)).norm_map v)
  change variance (fun y : Euc m => ⟪v,y⟫) ((ρ.prod G).map w) ≤ _
  rw [variance_map hL.aemeasurable hw.aemeasurable,hRow,variance_const_add (by fun_prop),
    variance_add_prod (hLρ.const_mul a) (hLG.const_mul b),
    variance_const_mul,variance_const_mul,hG]
  refine (add_le_add (mul_le_mul_of_nonneg_left hV (sq_nonneg _)) le_rfl).trans ?_
  have hVar : a^2*(t/(1+t))+b^2 ≤ t-T := by
    unfold a b
    rw [Real.sq_sqrt (by positivity)]
    apply (le_of_mul_le_mul_right ?_ (show 0 < t*(1+t) by positivity))
    field_simp
    nlinarith [sq_nonneg (t-T)]
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hVar (sq_nonneg _)

end
end DiffusionLower.Revision20261203
