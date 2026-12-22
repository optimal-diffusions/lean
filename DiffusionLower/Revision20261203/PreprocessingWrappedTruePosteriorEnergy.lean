import DiffusionLower.Revision20261203.PreprocessingWrappedFullPosteriorMoment

/-! Genuine uniform linear-in-dimension moment for all physically
normalized payloads and all measurable gates in [0,1]. -/
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4200000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_true_native_payload_posterior_energy {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (U : Fin n → Euc m) (_ : 0<n)
      (t : ℝ) (_ : 1≤t) (x : Euc m),
      (∫⁻ y, ENNReal.ofReal (‖y-wrappedBridgeCenter v t x‖^2) ∂
        (Dense.PhysicalChannel.posterior (periodicPayload U ell v) t x))≤ENNReal.ofReal (C*m) := by
  obtain ⟨C,hC,hU⟩ := wrapped_true_periodic_payload_posterior_uniform_moment hl hv
  refine ⟨C,hC,fun m n U hn t ht x => ?_⟩
  have ht0 : 0<t := by linarith
  let p := wrappedBridgeCenter v t x
  let g := fun u : Euc m => p+u
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  have hs0 := wrappedBridgeVariance_pos hv ht0
  have hs : 0<s := Real.toNNReal_pos.2 hs0
  have hS : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hs0.le
  let V := fun i => U i-p
  let μ := periodicPayload V ell (s:ℝ)
  let Q := Dense.PhysicalChannel.posterior (periodicPayload U ell v) t x
  have hMap : Q=μ.map g := by
    unfold Q μ
    rw [hS]
    exact actual_wrapped_periodic_payload_posterior U hn hl hv ht0 x
  have hg : Measurable g := measurable_const.add measurable_id
  have hB := (wrapped_periodicPayload_moment_bound V hn hl hs).1
  have hI : Integrable (fun y : Euc m => ‖y-p‖^2) Q := by
    rw [hMap,integrable_map_measure (by fun_prop) hg.aemeasurable]
    have hh := (memLp_two_iff_integrable_sq_norm (by fun_prop :
      AEStronglyMeasurable (id : Euc m → Euc m) μ)).1 hB
    have h (y : Euc m) : g y-p=y := by unfold g; abel
    simpa only [Function.comp_def,h,id_eq] using hh
  change (∫⁻ y, ENNReal.ofReal (‖y-p‖^2) ∂Q)≤_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hU m n U hn t ht x)

theorem wrapped_true_ambient_posterior_energy_uniform {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Type) [Fintype I] [Nonempty I] (r m : ℕ) (_hm : 1≤m)
      (c : I → Euc r) (A : I → Euc r → ℝ) (_hA : ∀ i,Measurable (A i))
      (_hB : ∀ i y,A i y∈Icc 0 1)
      (N : I → ℕ) (_hN : ∀ i,0<N i) (U : ∀ i,Fin (N i) → Euc m)
      (_hZ : ∀ i, 1/2≤empiricalWrappedReal (U i) ell v 0)
      (R : ℝ) (_hR : ∀ i,‖c i‖^2≤R) (t : ℝ) (_ht : 1≤t) (w : Euc (r+m)),
      let e := physicalBlockSplit r m
      let P := wrappedGatedAmbientPrior c A (fun i => periodicPayload (U i) ell v) (physicalShiftGaussian v 0)
      let M := Dense.PhysicalChannel.posterior P t w
      let a := e.symm ((1/(1+t)) • (e w).1,wrappedBridgeCenter v t (e w).2)
      MemLp (fun y => y-a) 2 M ∧ (∫ y, ‖y-a‖^2 ∂M)≤C*(r+m+R) := by
  obtain ⟨C₁,hC₁,hE⟩ := wrapped_payload_scalar_envelope_exponential hl hv
  obtain ⟨C₂,hC₂,hP⟩ := wrapped_true_native_payload_posterior_energy hl hv
  let C₃ := max C₂ (2*v*log 2)
  let C₄ := 8*(log 4+log 2+C₁+log 2+1)+C₃
  have hL2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have hL4 : 0≤log (4:ℝ) := log_nonneg (by norm_num)
  have hC₃ : 0<C₃ := hC₂.trans_le (le_max_left ..)
  have hC₄ : 0<C₄ := by unfold C₄; positivity
  refine ⟨C₄,hC₄,fun I _ _ r m hm c A hA hB N hN U hZ R hR t ht w => ?_⟩
  intro e P M a
  let z := (e w).1
  let x := (e w).2
  let p := wrappedBridgeCenter v t x
  let cloud := fun i => periodicPayload (U i) ell v
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  have ht0 : 0<t := by linarith
  have hCloud (i : I) : IsProbabilityMeasure (cloud i) :=
    (wrapped_periodic_normalizer_positive_finite (U i) (hN i) hl hv 0).elim
      (fun h0 hT => periodicPayload_probability _ _ _ h0 hT)
  let K := log 2+C₁*m
  have hK (i : I) : smoothedDensity (cloud i) t x≤exp K*smoothedDensity base t x := by
    let _ : IsProbabilityMeasure (cloud i) := hCloud i
    have hbase : smoothedDensity base t x=gaussianKernel m (v+t) x := by
      rw [←wrappedPosHeat_toReal_eq_smoothedDensity base ht0,wrappedPosHeat_gaussian _ _ hv ht0,
        ENNReal.toReal_ofReal (gaussianKernel_pos (add_pos hv ht0) _).le]
    rw [←wrappedPosHeat_toReal_eq_smoothedDensity (cloud i) ht0, hbase]
    change (∫⁻ y, ENNReal.ofReal (gaussianKernel m t (x-y)) ∂periodicPayload (U i) ell v).toReal≤_
    rw [actual_wrapped_real_payload_density _ _ hv ht0 x]
    rw [mul_comm (exp K)]
    apply mul_le_mul_of_nonneg_left _ (gaussianKernel_pos (add_pos hv ht0) _).le
    have hAbs := (actual_wrapped_compact_payload_envelope (U i) (hN i) hl hv ht0 (hZ i) x).1
    have hTiny := hE m hm t (by linarith) 
    have h := (le_abs_self (wrappedPayloadRatioReal (U i) ell v t x-1)).trans (hAbs.trans hTiny)
    have hOne : (1:ℝ)≤exp (C₁*m) := one_le_exp (by positivity)
    unfold K
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    linarith only [h,hOne]
  have hb : (∫⁻ y, ENNReal.ofReal (‖y-p‖^2) ∂Dense.PhysicalChannel.posterior base t x)≤
      ENNReal.ofReal (C₃*m) := by
    unfold base
    rw [wrapped_true_gaussian_noisy_posterior hv ht0]
    have hs := wrappedBridgeVariance_pos hv ht0
    refine (wrapped_gaussian_centered_lintegral_second_moment hs p).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hV : wrappedBridgeVariance v t≤v := by
      unfold wrappedBridgeVariance
      apply (div_le_iff₀ (by positivity : 0<v+t)).2
      nlinarith only [sq_nonneg v]
    have H : 2*wrappedBridgeVariance v t*log 2≤2*v*log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) hL2
    exact mul_le_mul_of_nonneg_right (H.trans (le_max_right _ _)) (Nat.cast_nonneg _)
  have hc (i : I) : (∫⁻ y, ENNReal.ofReal (‖y-p‖^2) ∂Dense.PhysicalChannel.posterior (cloud i) t x)≤
      ENNReal.ofReal (C₃*m) :=
    (hP m (N i) (U i) (hN i) t ht x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
  have h := wrapped_ambient_centered_posterior_energy c A hA hB cloud hCloud base z x p ht0
    hR (by unfold K; positivity) (by positivity) hK hb hc
  change MemLp (fun y => y-a) 2 (Dense.PhysicalChannel.posterior P t (e.symm (z,x))) ∧ _ at h
  have hw : e.symm (z,x)=w := e.symm_apply_apply w
  rw [hw] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hr0 : 0≤(r:ℝ) := Nat.cast_nonneg _
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hR0 : 0≤R := (sq_nonneg _).trans (hR (Classical.choice ‹Nonempty I›))
  unfold K C₄
  nlinarith only [hr0,hm1,hR0,hC₃,hL2,hL4,hC₁,
    mul_nonneg hL2 hr0,mul_nonneg hL2 (sub_nonneg.2 hm1),
    mul_nonneg hL4 (sub_nonneg.2 hm1),mul_nonneg hC₁.le (add_nonneg hr0 hR0),
    mul_nonneg hL2 hR0,mul_nonneg hL4 hr0,mul_nonneg hL4 hR0,
    mul_nonneg hC₃.le (add_nonneg hr0 hR0)]

end
end DiffusionLower.Revision20261203
