import DiffusionLower.Revision20261203.PreprocessingWrappedJointMixture

/-! Actual ambient score identity for the wrapped construction. No
finite-moment supposition is needed merely to differentiate the
bounded Gaussian heat kernel at a strictly positive time. -/

open MeasureTheory ProbabilityTheory Real Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
variable {d : ℕ}

private theorem wrapped_normalizer_spatial_deriv_norm (a : ℝ) (x y : Euc d) :
    ‖(-SqrtDiffusion.Channel.quadraticWeight a x y) • innerSL ℝ (x-a • y)‖ ≤ 1 := by
  let r := ‖x-a • y‖
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (SqrtDiffusion.Channel.quadraticWeight_pos a x y).le,
    innerSL_apply_norm]
  change exp (-r^2/2)*r ≤ 1
  have hr : r ≤ 1+r^2/2 := by nlinarith only [sq_nonneg (r-1)]
  have hu : r ≤ exp (r^2/2) := hr.trans (by linarith [add_one_le_exp (r^2/2)])
  calc
    _ ≤ exp (-r^2/2)*exp (r^2/2) := mul_le_mul_of_nonneg_left hu (exp_nonneg _)
    _ = _ := by rw [← exp_add,show -r^2/2+r^2/2=0 by ring,exp_zero]

theorem wrapped_smoothedDensity_differentiable (mu : Measure (Euc d)) [IsFiniteMeasure mu]
    {t : ℝ} (ht : 0 < t) : Differentiable ℝ (smoothedDensity mu t) := by
  let a := (sqrt t)⁻¹
  let F := fun x y : Euc d => SqrtDiffusion.Channel.quadraticWeight a x y
  let G := fun x y : Euc d => (-F x y) • innerSL ℝ (x-a • y)
  have hDiff (x : Euc d) : HasFDerivAt (fun z => ∫ y, F z y ∂mu)
      (∫ y, G x y ∂mu) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ:=mu) (F:=F) (F':=G) (bound:=fun _ => 1) (s:=Set.univ) Filter.univ_mem
    · exact Filter.Eventually.of_forall (fun q => by unfold F SqrtDiffusion.Channel.quadraticWeight; fun_prop)
    · exact SqrtDiffusion.Channel.integrable_quadraticWeight mu _ _
    · unfold G F SqrtDiffusion.Channel.quadraticWeight
      fun_prop
    · exact Filter.Eventually.of_forall (fun y z _ => wrapped_normalizer_spatial_deriv_norm a z y)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall (fun y z _ => SqrtDiffusion.Channel.hasFDerivAt_quadraticWeight a z y)
  have hNorm : Differentiable ℝ (fun z => ∫ y, F z y ∂mu) :=
    fun z => (hDiff z).differentiableAt
  have hEq : smoothedDensity mu t = fun z => Dense.PhysicalChannel.densityConstant d t*
      (∫ y, F (a • z) y ∂mu) := by
    funext z
    exact Dense.PhysicalChannel.smoothedDensity_eq_quadratic mu ht z
  rw [hEq]
  apply Differentiable.const_mul
  exact hNorm.comp (by fun_prop : Differentiable ℝ (fun z : Euc d => a • z))

theorem wrapped_log_density_ratio_gradient (mu nu : Measure (Euc d))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] {t : ℝ} (ht : 0 < t) (x : Euc d) :
    gradient (fun q => log (smoothedDensity mu t q/smoothedDensity nu t q)) x =
      exactScore mu t x-exactScore nu t x := by
  have hmu (q : Euc d) := Dense.PhysicalChannel.smoothedDensity_pos mu ht q
  have hnu (q : Euc d) := Dense.PhysicalChannel.smoothedDensity_pos nu ht q
  have hDmu := (wrapped_smoothedDensity_differentiable mu ht x).hasFDerivAt
  have hDnu := (wrapped_smoothedDensity_differentiable nu ht x).hasFDerivAt
  have hGrad := (hDmu.log (hmu x).ne').sub (hDnu.log (hnu x).ne')
  have hEq : (fun q => log (smoothedDensity mu t q/smoothedDensity nu t q)) =
      (fun q => log (smoothedDensity mu t q)-log (smoothedDensity nu t q)) :=
    funext (fun q => log_div (hmu q).ne' (hnu q).ne')
  rw [hEq]
  unfold gradient exactScore
  change (toDual ℝ (Euc d)).symm
    (fderiv ℝ ((fun q => log (smoothedDensity mu t q)) - (fun q => log (smoothedDensity nu t q))) x) = _
  rw [hGrad.fderiv]
  simp only [map_sub,map_smul]
  rfl

theorem wrappedPosHeat_toReal_eq_smoothedDensity (mu : Measure (Euc d)) [IsProbabilityMeasure mu]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    (wrappedPosHeat mu t x).toReal = smoothedDensity mu t x := by
  unfold wrappedPosHeat
  rw [← Dense.PhysicalChannel.ofReal_smoothedDensity mu ht x,
    ENNReal.toReal_ofReal (Dense.PhysicalChannel.smoothedDensity_pos mu ht x).le]

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

def wrappedPhysicalFieldRatio (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v t : ℝ) (q : Euc (r+m)) : ℝ :=
  let p := physicalBlockSplit r m q
  1+∑ i, wrappedPublicLabelPosterior c p.1 t i * trueWrappedBridgeGate (c i) p.1 t (A i) *
    (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t p.2-1)

theorem wrapped_actual_ambient_score_correction (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (q : Euc (r+m)) :
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    exactScore prior t q-exactScore pubRef t q =
      gradient (fun q' => log (wrappedPhysicalFieldRatio c A n U ell v t q')) q := by
  intro cloud base prior pubRef
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  have hP (i : I) : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hL hv (hn i) (U i)
  let _ : IsProbabilityMeasure prior := wrappedGatedAmbientPrior_probability c A hA hB cloud hP base
  let _ : IsProbabilityMeasure pubRef := wrappedGatedAmbientPrior_probability c (fun _ _=>0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) cloud hP base
  have hF (q' : Euc (r+m)) : smoothedDensity prior t q' / smoothedDensity pubRef t q' =
      wrappedPhysicalFieldRatio c A n U ell v t q' := by
    let p := physicalBlockSplit r m q'
    have H := wrapped_gated_ambient_native_ratio c A hA hB n hn U hL hv ht p.1 p.2
    dsimp only at H
    change (wrappedPosHeat prior t ((physicalBlockSplit r m).symm p)).toReal /
      (wrappedPosHeat pubRef t ((physicalBlockSplit r m).symm p)).toReal = _ at H
    simp only [p,ContinuousLinearEquiv.symm_apply_apply,wrappedPosHeat_toReal_eq_smoothedDensity _ ht] at H
    exact H
  have H := wrapped_log_density_ratio_gradient prior pubRef ht q
  simp_rw [hF] at H
  exact H.symm

end
end DiffusionLower.Revision20261203
