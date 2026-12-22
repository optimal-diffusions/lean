import DiffusionLower.Revision20261203.PreprocessingWrappedBridgeDerivatives
import DiffusionLower.Revision20261203.PreprocessingLabeledSpatialGateLip

/-! Actual quotient differentiation for the gate and bounded,
posterior-weighted derivatives of the physical label responsibilities. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
variable {r : ℕ} {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem wrappedPublicLabelPosterior_eq_denseWeight
    (c : I → Euc r) (z : Euc r) {t : ℝ} (ht : 0<t) (i : I) :
    wrappedPublicLabelPosterior c z t i = denseLabelWeight c (1+t) z i :=
  wrappedPublicLabelPosterior_eq_publicLabelWeight c z ht i

theorem wrappedPublicLabelPosterior_fderiv_bound
    (c : I → Euc r) (z : Euc r) {t R : ℝ} (ht : 0<t) (hR : 0≤R)
    (i : I) (hC : ∀ j, ‖c j-c i‖ ≤ R) :
    let w := wrappedPublicLabelPosterior c z t i
    ‖fderiv ℝ (fun y => wrappedPublicLabelPosterior c y t i) z‖ ≤
      (w/(1+t))*(R*(1-w)) := by
  intro w
  have hD := denseLabelWeight_hasFDerivAt c (show 0<1+t by positivity) i z
  simp_rw [wrappedPublicLabelPosterior_eq_denseWeight c _ ht]
  rw [hD.fderiv,innerSL_apply_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (denseLabelWeight_nonneg c _ _ _) (by positivity))]
  have hB : ‖c i - ∑ j, denseLabelWeight c (1+t) z j • c j‖≤
      R*(1-denseLabelWeight c (1+t) z i) := by
    rw [norm_sub_rev]
    exact dense_conditional_center_label_error c z i (1+t) R hR hC
  have hw : w=denseLabelWeight c (1+t) z i := wrappedPublicLabelPosterior_eq_denseWeight c z ht i
  rw [hw]
  exact mul_le_mul_of_nonneg_left hB
    (div_nonneg (denseLabelWeight_nonneg c _ _ _) (by positivity))

theorem wrappedPublicLabelPosterior_differentiable (c : I → Euc r) {t : ℝ}
    (ht : 0<t) (i : I) : Differentiable ℝ (fun y => wrappedPublicLabelPosterior c y t i) := by
  intro z
  simp_rw [wrappedPublicLabelPosterior_eq_denseWeight c _ ht]
  exact (denseLabelWeight_hasFDerivAt c (by positivity : 0<1+t) i z).differentiableAt

theorem wrapped_true_bridge_gate_differentiable (c : Euc r) {t : ℝ} (ht : 0<t)
    (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1) :
    Differentiable ℝ (fun z => trueWrappedBridgeGate c z t A) := by
  let P := physicalShiftGaussian 1 c
  let _ : IsProbabilityMeasure P := physicalShiftGaussian_probability (by norm_num) c
  let f := fun y => ENNReal.ofReal (A y/2)
  let Q := P.withDensity f
  have hf : Measurable f := (hA.div_const 2).ennreal_ofReal
  let _ : IsFiniteMeasure Q := ⟨by
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have H : (∫⁻ y, f y ∂P)≤∫⁻ _ : Euc r, 1 ∂P := by
      apply lintegral_mono
      intro y
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith only [(hB y).2])
    exact H.trans_lt (by simp)⟩
  have hEq (z : Euc r) :
      trueWrappedBridgeGate c z t A = smoothedDensity Q t z / gaussianKernel r (1+t) (z-c) := by
    have H := actual_wrapped_weighted_label_bridge c z ht f hf
    change wrappedPosHeat Q t z = _
      at H
    have H' := congrArg ENNReal.toReal H
    rw [show wrappedPosHeat Q t z = ENNReal.ofReal (smoothedDensity Q t z) from
      (Dense.PhysicalChannel.ofReal_smoothedDensity Q ht z).symm,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (gaussianKernel_pos (by positivity : 0<1+t) _).le,
      ENNReal.toReal_ofReal] at H'
    · change smoothedDensity Q t z = gaussianKernel r (1+t) (z-c)*trueWrappedBridgeGate c z t A at H'
      exact (eq_div_iff (gaussianKernel_pos (by positivity : 0<1+t) _).ne').2
        (by simpa only [mul_comm] using H'.symm)
    · exact integral_nonneg (fun _ => (gaussianKernel_pos ht _).le)
  simp_rw [hEq]
  have H : Differentiable ℝ (fun z : Euc r => gaussianKernel r (1+t) (z-c)) := by
    have hEq : (fun z => gaussianKernel r (1+t) (z-c)) =
        smoothedDensity (Measure.dirac c) (1+t) :=
      funext (fun z => (smoothedDensity_dirac c (1+t) z).symm)
    rw [hEq]
    exact wrapped_smoothedDensity_differentiable _ (by positivity : 0<1+t)
  change Differentiable ℝ (fun z : Euc r => smoothedDensity Q t z/gaussianKernel r (1+t) (z-c))
  intro z
  simp_rw [div_eq_mul_inv]
  exact (wrapped_smoothedDensity_differentiable Q ht z).mul
    ((H z).inv (gaussianKernel_pos (by positivity : 0<1+t) (z-c)).ne')

end
end DiffusionLower.Revision20261203
