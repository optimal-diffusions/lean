import DiffusionLower.Revision20261203.PreprocessingWrappedExactPosterior

/-! Uniform O(m) centered payload variance on the real physical
Gaussian posterior at t≥1, all phases and all payload points. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3200000

theorem wrapped_scalar_upper_antitone_positive {ell : ℝ} (hl : 0<ell)
    {a b : ℝ≥0} (ha : 0<a) (hab : a≤b) :
    wrappedScalarUpper ell b≤wrappedScalarUpper ell a := by
  have hLo : 0<sqrt (2*π*(a:ℝ)) := by positivity [NNReal.coe_pos.2 ha]
  have hS : sqrt (2*π*(a:ℝ))≤sqrt (2*π*(b:ℝ)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hab) (by positivity))
  have hHi : 0<sqrt (2*π*(b:ℝ)) := hLo.trans_le hS
  have H := (inv_le_inv₀ hHi hLo).2 hS
  unfold wrappedScalarUpper
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hl.le) (by norm_num)) 1

theorem wrapped_periodic_gaussian_uniform_moment_coefficient {ell : ℝ} (hl : 0<ell)
    {a b : ℝ≥0} (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ s∈Icc a b,
      4*(s:ℝ)*log (sqrt 2*wrappedScalarUpper ell (2*s)/wrappedScalarLower ell s)≤C := by
  obtain ⟨A,Q,hA,_hQ,hC⟩ := wrapped_compact_information_constants (hi:=b) hl ha
  refine ⟨1+4*(b:ℝ)*(log (sqrt 2)+A),by positivity [log_nonneg (show 1≤sqrt (2:ℝ) by norm_num)],?_⟩
  intro s hs
  have hs0 : 0<s := ha.trans_le hs.1
  have hLow := wrappedScalarLower_pos hl hs0
  have hUp : 0<wrappedScalarUpper ell (2*s) := by unfold wrappedScalarUpper; positivity
  have hUp' : 0<wrappedScalarUpper ell s := by unfold wrappedScalarUpper; positivity
  have hLe : s≤2*s := by rw [two_mul]; exact le_add_of_nonneg_right zero_le
  have H := log_le_log hUp (wrapped_scalar_upper_antitone_positive hl hs0 hLe)
  have hL : log (1:ℝ)≤log (sqrt 2) :=
    log_le_log zero_lt_one (by norm_num : (1:ℝ)≤sqrt 2)
  rw [log_one] at hL
  rw [log_div (by positivity) hLow.ne',log_mul (by positivity : sqrt (2:ℝ)≠0) hUp.ne']
  have hB : (s:ℝ)≤b := NNReal.coe_le_coe.2 hs.2
  calc
    _ ≤ 4*(s:ℝ)*(log (sqrt 2)+A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [H,(hC s hs).1]
    _ ≤ 4*(b:ℝ)*(log (sqrt 2)+A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (add_nonneg hL hA)
    _ ≤ _ := by linarith

theorem wrapped_true_periodic_payload_posterior_uniform_moment {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (U : Fin n → Euc m) (_hn : 0<n) (t : ℝ), 1≤t → ∀ x : Euc m,
      let P := periodicPayload U ell v
      let p := wrappedBridgeCenter v t x
      (∫ y, ‖y-p‖^2 ∂Dense.PhysicalChannel.posterior P t x)≤C*m := by
  let a := Real.toNNReal (v/(1+v))
  let b := Real.toNNReal v
  have ha : 0<a := Real.toNNReal_pos.2 (by positivity)
  obtain ⟨C,hC,hBound⟩ := wrapped_periodic_gaussian_uniform_moment_coefficient (b:=b) hl ha
  refine ⟨C,hC,fun m n U hn t ht x => ?_⟩
  intro P p
  have ht' : 0<t := by linarith
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  have hs' : 0<wrappedBridgeVariance v t := wrappedBridgeVariance_pos hv ht'
  have hs : 0<s := Real.toNNReal_pos.2 hs'
  have hS : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hs'.le
  have hsB : s∈Icc a b := by
    constructor
    · apply Real.toNNReal_mono
      have H := wrappedBridgeVariance_mono_time hv (by norm_num : 0<(1:ℝ)) ht
      simpa only [wrappedBridgeVariance,mul_one,add_comm] using H
    · apply Real.toNNReal_mono
      unfold wrappedBridgeVariance
      apply (div_le_iff₀ (by positivity : 0<v+t)).2
      nlinarith only [sq_nonneg v]
  let V := fun j => U j-p
  let g := fun u : Euc m => p+u
  let μ := periodicPayload V ell (s:ℝ)
  have hPost : Dense.PhysicalChannel.posterior P t x=μ.map g := by
    unfold μ
    rw [hS]
    exact actual_wrapped_periodic_payload_posterior U hn hl hv ht' x
  have hG : Measurable g := measurable_const.add measurable_id
  have hEven : AEStronglyMeasurable (fun y : Euc m => ‖y-p‖^2) (μ.map g) := by fun_prop
  rw [hPost,integral_map hG.aemeasurable hEven]
  have H (u : Euc m) : g u-p=u := by unfold g; abel
  simp only [H]
  refine (wrapped_periodicPayload_moment_bound V hn hl hs).2.trans ?_
  exact mul_le_mul_of_nonneg_right (hBound s hsB) (Nat.cast_nonneg _)

end
end DiffusionLower.Revision20261203
