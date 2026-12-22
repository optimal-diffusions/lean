import DiffusionLower.Revision20261203.PreprocessingWrappedLocalEvents
import DiffusionLower.Revision20261203.PreprocessingWrappedCompactScore

/-! Actual one-read visibility: all nonisolated choices are dormant,
including at positive variances below the accuracy window. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3200000
variable {r m n : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

omit [DecidableEq I] in
theorem wrapped_isolated_public_weight_slope_small
    (c : I → Euc r) (z : Euc r) (i : I) {t R a ρ : ℝ} (ht : 0<t)
    (hR : 0≤R) (hC : ∀ j,‖c j-c i‖≤R) (hSep : ∀ j≠i,a≤‖c j-c i‖^2)
    (hi : isolatedLabel c z i)
    (hSmall : R*((Fintype.card I:ℝ)*exp (-a/(4*(1+t))))≤ρ) :
    ‖fderiv ℝ (fun y => wrappedPublicLabelPosterior c y t i) z‖ ≤ ρ := by
  let w := wrappedPublicLabelPosterior c z t i
  have hw : 0≤w := wrappedPublicLabelPosterior_nonnegative c z ht i
  have hw1 : w≤1 := by
    unfold w
    rw [← wrappedPublicLabelPosterior_sum c z ht]
    exact Finset.single_le_sum (fun j _ => wrappedPublicLabelPosterior_nonnegative c z ht j) (Finset.mem_univ _)
  have hIso := isolatedLabel_public_weight c z (by positivity : 0<1+t) hSep hi
  have hIso' : 1-w≤(Fintype.card I:ℝ)*exp (-a/(4*(1+t))) := by
    simpa only [w,wrappedPublicLabelPosterior_eq_publicLabelWeight c z ht i] using hIso
  have H := wrappedPublicLabelPosterior_fderiv_bound c z ht hR i hC
  refine H.trans ?_
  change w/(1+t)*(R*(1-w))≤ρ
  have hD : w/(1+t)≤1 :=
    (div_le_self hw (by linarith)).trans hw1
  exact ((mul_le_of_le_one_left (mul_nonneg hR (sub_nonneg.2 hw1)) hD).trans
    (mul_le_mul_of_nonneg_left hIso' hR)).trans hSmall

theorem actual_wrapped_nonisolated_local_clip_zero
    (c : I → Euc r) (i : I) [Nonempty {j : I // j≠i}] (hSep : ∀ j≠i,c j≠c i)
    (U : Fin n → Fin m → ℝ) (hn : 0<n)
    {ell v t eps K R L a V : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t) (he : 0<eps)
    (hK : 0≤K) (hR : 0≤R) (hL : 0≤L) (ha : 0≤a)
    (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hC : ∀ j,‖c j-c i‖≤R) (q : Euc (r+m))
    (hi : ¬isolatedLabel c (physicalBlockSplit r m q).1 i)
    (hGap : ∀ j≠i,V+1+a≤‖c j-c i‖/(4*(1+t)))
    (hPayload : |wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t (physicalBlockSplit r m q).2-1|≤K)
    (hPayloadD : ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t)
      (physicalBlockSplit r m q).2‖≤K)
    (hBudget : sqrt t*(exp (-a^2/2)*K*(1+L+R))≤eps/4) :
    let A := fun g => wrappedCloudActivation (V-wrappedLabelConeMaximum c i g)
    wrappedScoreClip t eps (gradient (fun y => log (wrappedLocalRatio c i A U ell v t y)) q)=0 := by
  intro A
  let z := (physicalBlockSplit r m q).1
  let η := (1/2)*exp (-a^2/2)
  let w := wrappedPublicLabelPosterior c z t i
  have hMeas : Measurable A := wrappedCloudActivation_properties.1.comp
    (measurable_const.sub (gaussianHardMaximum_continuous _ _).measurable)
  have hB (g : Euc r) : A g∈Icc 0 1 := wrappedCloudActivation_properties.2.2.2.1 _
  have H := wrapped_nonisolated_gate_value_and_derivative c z i hSep wrappedCloudActivation
    wrappedCloudActivation_properties.1 ht hL hLip wrappedCloudActivation_properties.2.1
    wrappedCloudActivation_properties.2.2.1 wrappedCloudActivation_properties.2.2.2.1 hi ha hGap
  have hD : ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t A) z‖≤L*η := by
    refine H.2.trans ?_
    have hN : L/(2*(1+t))≤L/2 := by
      rw [div_mul_eq_div_div]
      exact div_le_self (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_right hN (exp_nonneg _)).trans_eq (by unfold η; ring)
  let f := wrappedAmbientBookTerm c A i U ell v t
  let G := wrappedLocalRatio c i A U ell v t
  have hEq : G=fun y => 1+f y := rfl
  have hFD := wrapped_ambient_single_book_value_gradient_budget c A i hMeas hB U hn hl hv ht
    hK hR hL (by positivity) hC q H.1 hD hPayload hPayloadD
  have hGD : HasFDerivAt G (fderiv ℝ f q) q := by
    rw [hEq]
    exact hFD.1.hasFDerivAt.const_add 1
  have hG : 1/2≤G q := by
    let wc := fun _ : I => n
    let Ws := fun _ : I => U
    let As := fun _ : I => A
    change 1/2≤wrappedLocalRatio c i (As i) (Ws i) ell v t q
    rw [← wrapped_single_ratio_is_literal_local_ratio c As wc Ws ell v t q i]
    apply wrapped_span_joint_ratio_floor c (wrappedSingleLabelGate As i) _ _ wc (fun _ => hn) Ws hl hv ht
    · intro j
      by_cases H : j=i <;> simp [wrappedSingleLabelGate,H,As,hMeas,measurable_const]
    · intro j y
      by_cases H : j=i <;> simp [wrappedSingleLabelGate,H,As,hB]
  have hw1 : w≤1 := by
    unfold w
    rw [←wrappedPublicLabelPosterior_sum c z ht]
    exact Finset.single_le_sum (fun j _ => wrappedPublicLabelPosterior_nonnegative c z ht j) (Finset.mem_univ _)
  have hNorm := wrapped_log_ratio_gradient_norm_le G q hGD.differentiableAt hG
  rw [hGD.fderiv] at hNorm
  have hSome : ‖gradient (fun q' => log (G q')) q‖≤exp (-a^2/2)*K*(1+L+R) := by
    refine hNorm.trans ?_
    have h := mul_le_mul_of_nonneg_left hFD.2.2 (show 0≤(2:ℝ) by norm_num)
    change 2*‖fderiv ℝ f q‖≤2*(w*η*K*(1+L+R)) at h
    have H' := mul_le_mul_of_nonneg_right hw1 (show 0≤exp (-a^2/2)*K*(1+L+R) by positivity)
    unfold η at h
    nlinarith only [h,H']
  apply wrappedScoreClip_zero ht he
  exact (mul_le_mul_of_nonneg_left hSome (sqrt_nonneg _)).trans hBudget

end
end DiffusionLower.Revision20261203
