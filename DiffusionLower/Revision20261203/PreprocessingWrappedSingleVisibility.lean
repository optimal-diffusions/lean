import DiffusionLower.Revision20261203.PreprocessingWrappedLateScore
import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdOdds
import DiffusionLower.Revision20261203.PreprocessingWrappedA20

/-! The actual single-label score pays only the actual A.20 payload
failure and the actual random bridge-threshold failure, plus the
deterministic public responsibility derivative. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000
variable {r m n : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem actual_wrapped_local_log_gradient_small_on_good
    (c : I → Euc r) (i : I) (A : Euc r → ℝ)
    (hA : Measurable A) (hB : ∀ y, A y∈Icc 0 1)
    (U : Fin n → Fin m → ℝ) (hn : 0<n)
    {ell v t ρ : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t) (_hρ : 0≤ρ) (hρ1 : ρ≤1)
    (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i)
      (physicalBlockSplit r m q).1‖≤ρ)
    (hGate : ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t A)
      (physicalBlockSplit r m q).1‖≤ρ)
    (hPayload : U∉wrappedA20Bad ell v t ρ (physicalBlockSplit r m q).2) :
    ‖gradient (fun q' => log (wrappedLocalRatio c i A U ell v t q')) q‖≤4*ρ := by
  let z := (physicalBlockSplit r m q).1
  let x := (physicalBlockSplit r m q).2
  let w := fun y => wrappedPublicLabelPosterior c y t i
  let a := fun y => trueWrappedBridgeGate (c i) y t A
  let D := wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t
  have hw : DifferentiableAt ℝ w z := wrappedPublicLabelPosterior_differentiable c ht i z
  have ha : DifferentiableAt ℝ a z := wrapped_true_bridge_gate_differentiable (c i) ht A hA hB z
  have hD : DifferentiableAt ℝ D x := wrappedPayloadRatioReal_differentiable (wrappedPhaseCloud U) hl hn hv ht x
  have hw₀ : 0≤w z := wrappedPublicLabelPosterior_nonnegative c z ht i
  have hw₁ : w z≤1 := by
    rw [← wrappedPublicLabelPosterior_sum c z ht]
    exact Finset.single_le_sum
      (f:=fun j => wrappedPublicLabelPosterior c z t j)
      (fun j _ => wrappedPublicLabelPosterior_nonnegative c z ht j) (Finset.mem_univ i)
  have haB : 0≤a z ∧ a z≤1/2 :=
    true_wrapped_gate_nonnegative_and_atMostHalf (c i) z ht A hA hB
  have hD₀ : 0≤D x := by
    unfold D wrappedPayloadRatioReal empiricalWrappedReal
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp : (D x≤ρ ∨ |D x-1|≤ρ) ∧ ‖fderiv ℝ D x‖ ≤ρ := by
    simpa only [wrappedA20Bad,Set.mem_ofPred_eq,not_not] using hPayload
  have hDev : |D x-1|≤1 := by
    rcases hp.1 with H | H
    · exact abs_le.2 ⟨by linarith only [hD₀],by linarith only [H,hρ1]⟩
    · exact H.trans hρ1
  have hwa : 0≤w z*a z ∧ w z*a z≤1/2 :=
    ⟨mul_nonneg hw₀ haB.1,(mul_le_of_le_one_left haB.1 hw₁).trans haB.2⟩
  have hAD : ‖fderiv ℝ (fun y => w y*a y) z‖≤(3/2)*ρ := by
    have H := wrapped_ambient_gate_product_fderiv w a z hw ha
    rw [abs_of_nonneg hw₀,abs_of_nonneg haB.1] at H
    have H₀ := mul_le_mul hw₁ hGate (norm_nonneg _) zero_le_one
    have H₁ := mul_le_mul haB.2 hWeight (norm_nonneg _) (by norm_num)
    linarith only [H,H₀,H₁]
  let G := fun q' : Euc (r+m) =>
    (w (physicalBlockSplit r m q').1*a (physicalBlockSplit r m q').1)*
      (D (physicalBlockSplit r m q').2-1)
  have hDG : DifferentiableAt ℝ G q ∧ ‖fderiv ℝ G q‖≤
      |w z*a z| * ‖fderiv ℝ D x‖+|D x-1| * ‖fderiv ℝ (fun y => w y*a y) z‖ :=
    wrapped_ambient_product_term_fderiv_bound (fun y => w y*a y) D q (hw.mul ha) hD
  have hBudget : ‖fderiv ℝ G q‖≤2*ρ := by
    have H := hDG.2
    rw [abs_of_nonneg hwa.1] at H
    have H₀ := mul_le_mul hwa.2 hp.2 (norm_nonneg _) (by norm_num)
    have H₁ := mul_le_mul hDev hAD (norm_nonneg _) zero_le_one
    linarith only [H,H₀,H₁]
  have hEq : wrappedLocalRatio c i A U ell v t=fun y => 1+G y := rfl
  rw [hEq]
  have hFloor : 1/2≤1+G q := by
    have H := mul_le_mul_of_nonneg_left (show -1≤D x-1 by linarith only [hD₀]) hwa.1
    change 1/2≤1+(w z*a z)*(D x-1)
    linarith only [H,hwa.2]
  have hF : DifferentiableAt ℝ (fun y => 1+G y) q := hDG.1.const_add 1
  refine (wrapped_log_ratio_gradient_norm_le (fun y => 1+G y) q hF hFloor).trans ?_
  rw [fderiv_const_add _]
  linarith only [hBudget]

theorem actual_wrapped_local_clip_zero_on_good
    (c : I → Euc r) (i : I) (A : Euc r → ℝ)
    (hA : Measurable A) (hB : ∀ y, A y∈Icc 0 1)
    (U : Fin n → Fin m → ℝ) (hn : 0<n)
    {ell v t ρ eps : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (he : 0<eps) (hSize : sqrt t*(4*ρ)≤eps/4)
    (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i)
      (physicalBlockSplit r m q).1‖≤ρ)
    (hGate : ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t A)
      (physicalBlockSplit r m q).1‖≤ρ)
    (hPayload : U∉wrappedA20Bad ell v t ρ (physicalBlockSplit r m q).2) :
    wrappedScoreClip t eps (gradient (fun y => log (wrappedLocalRatio c i A U ell v t y)) q)=0 := by
  refine wrappedScoreClip_zero ht he _ ?_
  exact (mul_le_mul_of_nonneg_left
    (actual_wrapped_local_log_gradient_small_on_good c i A hA hB U hn hl hv ht hρ hρ1 q
      hWeight hGate hPayload) (sqrt_nonneg _)).trans hSize

end
end DiffusionLower.Revision20261203
