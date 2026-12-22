import DiffusionLower.Revision20261203.PreprocessingWrappedCompactScore

/-! A fixed compact Gaussian-variance interval gives an honest
dimension-exponential bound uniformly over all positive-time queries
above 1/2. The constant depends only on the fixed period and v. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000

theorem wrapped_payload_scalar_envelope_exponential {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ C : ℝ, 0<C ∧ ∀ m : ℕ, 1≤m → ∀ t : ℝ, 1/2≤t →
      let s := Real.toNNReal (wrappedBridgeVariance v t)
      1+2*(wrappedScalarUpper ell s)^m*(1+wrappedLogGradientUpper m ell s)≤exp (C*m) := by
  let lo := Real.toNNReal (wrappedBridgeVariance v (1/2))
  let hi := Real.toNNReal v
  have hLo : 0<lo := Real.toNNReal_pos.2 (wrappedBridgeVariance_pos hv (by norm_num))
  obtain ⟨A,Q,_hA,hQ,hAB⟩ := wrapped_compact_information_constants (hi:=hi) hl hLo
  let M := wrappedScalarUpper ell lo
  let W := 1+2*(1+Q)
  have hM1 : 1≤M := by
    unfold M wrappedScalarUpper
    exact le_add_of_nonneg_right (by positivity)
  have hW1 : 1≤W := by unfold W; linarith
  have hX : (1:ℝ)<W*(2*M) := by nlinarith only [hW1,hM1,mul_nonneg (sub_nonneg.2 hW1) (sub_nonneg.2 hM1)]
  refine ⟨log (W*(2*M)),log_pos hX,fun m hm t ht => ?_⟩
  intro s
  have ht' : 0<t := by linarith
  have hs : 0<s := Real.toNNReal_pos.2 (wrappedBridgeVariance_pos hv ht')
  have hsInt : s∈Icc lo hi := by
    refine ⟨Real.toNNReal_mono (wrappedBridgeVariance_mono_time hv (by norm_num) ht),?_⟩
    apply Real.toNNReal_mono
    unfold wrappedBridgeVariance
    apply (div_le_iff₀ (by positivity : 0<v+t)).2
    nlinarith only [sq_nonneg v]
  have hu : wrappedScalarUpper ell s≤M := by
    unfold M wrappedScalarUpper
    have hS : 0<sqrt (2*π*(lo:ℝ)) := by positivity [NNReal.coe_pos.2 hLo]
    have H : sqrt (2*π*(lo:ℝ))≤sqrt (2*π*(s:ℝ)) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hsInt.1) (by positivity))
    have hInv := (inv_le_inv₀ (hS.trans_le H) hS).2 H
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv hl.le) (by norm_num)
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hS : sqrt (m:ℝ)≤(2:ℝ)^m := by
    have hM : (m:ℝ)≤(2:ℝ)^m := by
      exact_mod_cast Nat.lt_pow_self (by omega : 1<(2:ℕ)) (n:=m) |>.le
    apply le_trans _ hM
    apply (sqrt_le_left (show 0≤(m:ℝ) by positivity)).2
    nlinarith only [mul_nonneg (show 0≤(m:ℝ) by positivity) (sub_nonneg.2 hm1)]
  have hp : 1≤(2*M)^m := one_le_pow₀ (by linarith) 
  have hG := (hAB s hsInt).2
  have hC : 0≤wrappedLogGradientUpper m ell s := by
    unfold wrappedLogGradientUpper
    exact mul_nonneg (sqrt_nonneg _) (div_nonneg (wrappedDerivativeUpper_nonneg hl _) (wrappedScalarLower_pos hl hs).le)
  have hGG : 1+wrappedLogGradientUpper m ell s≤(2:ℝ)^m*(1+Q) := by
    unfold wrappedLogGradientUpper
    have HH := mul_le_mul hS hG
      (div_nonneg (wrappedDerivativeUpper_nonneg hl _) (wrappedScalarLower_pos hl hs).le)
      (pow_nonneg (by norm_num) _)
    have Hp : 1≤(2:ℝ)^m := one_le_pow₀ (by norm_num)
    linarith only [HH,Hp]
  calc
    _ ≤ 1+2*M^m*((2:ℝ)^m*(1+Q)) := by
      apply add_le_add_right
      apply mul_le_mul _ hGG (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wrappedScalarUpper_nonneg hl _) hu _) (by norm_num)
    _ = 1+ (2*(1+Q))*((2*M)^m) := by rw [mul_pow]; ring
    _ ≤ W*((2*M)^m) := by unfold W; nlinarith only [hp]
    _ ≤ W^m*((2*M)^m) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ hW1 hm
    _ = _ := by rw [← mul_pow,mul_comm (log (W*(2*M))),exp_nat_mul,exp_log (zero_lt_one.trans hX)]

end
end DiffusionLower.Revision20261203
