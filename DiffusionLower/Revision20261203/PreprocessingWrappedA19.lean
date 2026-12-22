import DiffusionLower.Revision20261203.PreprocessingWrappedRetention
import DiffusionLower.Revision20261203.PreprocessingWrappedHighTime
import DiffusionLower.Revision20261203.PreprocessingWrappedDerivative

/-! Exact retention-to-all-time envelope for the literal normalized
periodic-payload law in (A.19). Constants are explicit here, before
the final exponential parameter calibration. -/

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

theorem actual_wrapped_real_payload_density (U : Fin n → Euc m) (ell : ℝ)
    {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : Euc m) :
    (∫⁻ y, ENNReal.ofReal (gaussianKernel m t (x-y)) ∂periodicPayload U ell v).toReal =
      gaussianKernel m (v+t) x * wrappedPayloadRatioReal U ell v t x := by
  rw [periodicPayload_convolution U ell hv ht, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (gaussianKernel_pos (add_pos hv ht) _).le]
  rfl

theorem wrappedBridgeVariance_mono_time {v t u : ℝ} (hv : 0 < v) (ht : 0 < t) (htu : t ≤ u) :
    wrappedBridgeVariance v t ≤ wrappedBridgeVariance v u := by
  have hu := ht.trans_le htu
  unfold wrappedBridgeVariance
  apply (div_le_div_iff₀ (add_pos hv ht) (add_pos hv hu)).2
  have H := mul_le_mul_of_nonneg_left htu (mul_nonneg hv.le hv.le)
  nlinarith

theorem actual_wrapped_A19_failure_probability {ell eta v start gap : ℝ}
    (hL : 0 < ell) (he0 : 0 ≤ eta) (he1 : eta < 1)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hstart : 0 < start) (hg : 0 < gap)
    (hV : (a:ℝ)+(b:ℝ) < v)
    (hS : (a:ℝ)+(b:ℝ)+gap ≤ wrappedBridgeVariance v start)
    (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let B := (wrappedScalarUpper ell (a+b))^m
    (Measure.pi (fun _ : Fin n => mu)).real
      {p | ∃ t, start ≤ t ∧ ∃ x,
        eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta) <
          |empiricalWrappedReal (wrappedPhaseCloud p) ell v 0-1|+
          |wrappedPayloadRatioReal (wrappedPhaseCloud p) ell v t x-1|+
          sqrt t*‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud p) ell v t) x‖} ≤
        ((N^m : ℕ):ℝ) * (2*exp (-((n:ℝ)*(eta/2))^2 /
          (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0)))) := by
  intro mu B
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let nu := Measure.pi (fun _ : Fin n => mu)
  let badRet := {p : Fin n → Fin m → ℝ | ∃ x,
    eta < |empiricalWrappedReal (wrappedPhaseCloud p) ell ((a+b:ℝ≥0):ℝ) x-1|}
  have hSub :
      {p : Fin n → Fin m → ℝ | ∃ t, start ≤ t ∧ ∃ x,
        eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta) <
          |empiricalWrappedReal (wrappedPhaseCloud p) ell v 0-1|+
          |wrappedPayloadRatioReal (wrappedPhaseCloud p) ell v t x-1|+
          sqrt t*‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud p) ell v t) x‖}
      ⊆ badRet := by
    intro p hp
    obtain ⟨t, ht, x, hx⟩ := hp
    by_contra hnot
    have hBound (y : Euc m) :
        |empiricalWrappedReal (wrappedPhaseCloud p) ell ((a+b:ℝ≥0):ℝ) y-1| ≤ eta := by
      by_contra! H
      exact hnot ⟨y,H⟩
    have hfin := empirical_wrapped_ne_top hL (add_pos ha hb) (U:=wrappedPhaseCloud p) hn
    have hDiag := actual_wrapped_normalized_later_sqrt_envelope (wrappedPhaseCloud p) ell
      (NNReal.coe_pos.2 (add_pos ha hb)) he0 he1 hv (hstart.trans_le ht) hg hV
      (hS.trans (wrappedBridgeVariance_mono_time hv hstart ht)) hfin hBound x
    exact (not_lt_of_ge hDiag) hx
  exact (measureReal_mono (μ:=nu) hSub (measure_ne_top nu badRet)).trans
    (empirical_wrapped_retention_probability hL he0 ha hb hn hN hRes)

theorem wrappedWordReal_differentiable_in_center {ell : ℝ} (hL : 0 < ell)
    {s : ℝ≥0} (hs : 0 < s) (u : Fin m → ℝ) :
    Differentiable ℝ (fun p : Euc m => wrappedWordReal ell s p u) := by
  have h1 : Differentiable ℝ (realWrappedGaussian ell s) :=
    fun z => (hasDerivAt_realWrappedGaussian hL hs z).differentiableAt
  have hProj (i : Fin m) : Differentiable ℝ (fun p : Euc m => p i) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) i).differentiable
  have hEq (p : Euc m) :
      wrappedWordReal ell s p u = ∏ i, realWrappedGaussian ell s (u i-p i) := by
    unfold wrappedWordReal wrappedWordENN
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => (realWrappedGaussian_eq_actual hL hs _).symm
  simp_rw [hEq]
  let f := fun (i : Fin m) (p : Euc m) => realWrappedGaussian ell s (u i-p i)
  have hd (i : Fin m) : Differentiable ℝ (f i) := h1.comp ((hProj i).const_sub (u i))
  intro p
  exact (HasFDerivAt.finsetProd (u:=Finset.univ) (g:=f)
    (g':=fun i => fderiv ℝ (f i) p) (fun i _ => (hd i p).hasFDerivAt)).differentiableAt

theorem empirical_wrapped_differentiable_in_center {ell : ℝ} (hL : 0 < ell)
    {s : ℝ≥0} (hs : 0 < s) (U : Fin n → Euc m) (hn : 0 < n) :
    Differentiable ℝ (empiricalWrappedReal U ell (s:ℝ)) := by
  have h (p : Euc m) := empirical_wrapped_average_real hL hs (U:=U) hn p
  show Differentiable ℝ (fun p => empiricalWrappedReal U ell (s:ℝ) p)
  simp_rw [h]
  apply Differentiable.const_mul
  exact Differentiable.fun_sum (fun i _ => wrappedWordReal_differentiable_in_center hL hs _)

theorem wrappedPayloadRatioReal_differentiable (U : Fin n → Euc m)
    {ell v t : ℝ} (hL : 0 < ell) (hn : 0 < n) (hv : 0 < v) (ht : 0 < t) :
    Differentiable ℝ (wrappedPayloadRatioReal U ell v t) := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  have hS := wrappedBridgeVariance_pos hv ht
  have hE : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hS.le
  have hs : 0 < s := by exact_mod_cast hE ▸ hS
  have H := empirical_wrapped_differentiable_in_center hL hs U hn
  rw [hE] at H
  unfold wrappedPayloadRatioReal wrappedBridgeCenter
  have hComp : Differentiable ℝ (fun x : Euc m =>
      empiricalWrappedReal U ell (wrappedBridgeVariance v t) ((v/(v+t)) • x)) :=
    H.comp (by fun_prop : Differentiable ℝ (fun x : Euc m => (v/(v+t)) • x))
  simp_rw [div_eq_mul_inv]
  exact hComp.mul_const _

end
end DiffusionLower.Revision20261203
