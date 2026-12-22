import DiffusionLower.Revision20261203.PreprocessingWrappedEarlyScore
import DiffusionLower.Revision20261203.PreprocessingWrappedVisibilityScale

/-! An honest deterministic compact-window score bound for the actual
finite periodic mixtures. Only the genuine late-event normalizer is
used; no statement is made about an inadmissible inverse likelihood. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000
variable {m n : ℕ}

theorem wrapped_empirical_word_norm_and_derivative
    (U : Fin n → Euc m) (hn : 0<n) {ell : ℝ} (hl : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (x : Euc m) :
    let H := empiricalWrappedReal U ell (s:ℝ)
    H x≤(wrappedScalarUpper ell s)^m ∧
    ‖fderiv ℝ H x‖≤wrappedLogGradientUpper m ell s *(wrappedScalarUpper ell s)^m := by
  intro H
  let W := fun i : Fin n => fun x : Euc m => wrappedWordReal ell s x (fun j => U i j)
  let V := wrappedLogGradientUpper m ell s
  let B := (wrappedScalarUpper ell s)^m
  have hH : H=fun x => (n:ℝ)⁻¹*∑ i,W i x :=
    funext (fun x => empirical_wrapped_average_real hl hs hn x)
  have hB (i : Fin n) := wrappedWordReal_mem_Icc hl hs x (fun j => U i j)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hSum (f : Fin n → ℝ) {K : ℝ} (h : ∀ i, f i≤K) :
      (n:ℝ)⁻¹*∑ i, f i≤K := by
    have H' := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin n))) => h i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H'
    apply (mul_le_mul_of_nonneg_left H' (inv_nonneg.2 hn0.le)).trans_eq
    field_simp
  constructor
  · rw [hH]
    exact hSum (fun i => W i x) (fun i => (hB i).2)
  · have hD (i : Fin n) := wrappedWord_hasFDerivAt hl hs x (fun j => U i j)
    have hD' : HasFDerivAt H ((n:ℝ)⁻¹ • ∑ i, fderiv ℝ (W i) x) x := by
      rw [hH]
      exact (HasFDerivAt.fun_sum (u:=Finset.univ)
        (fun i _ => (hD i).differentiableAt.hasFDerivAt)).const_mul _
    rw [hD'.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hn0.le)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn0.le)).trans ?_
    apply hSum
    intro i
    rw [(hD i).fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hB i).1,
      (toDual ℝ (Euc m)).norm_map,mul_comm]
    exact mul_le_mul (wrappedLogGradient_norm_le hl hs _ _) (hB i).2 (hB i).1
      (mul_nonneg (sqrt_nonneg _) (div_nonneg (wrappedDerivativeUpper_nonneg hl _) (wrappedScalarLower_pos hl hs).le))

theorem actual_wrapped_compact_payload_envelope
    (U : Fin n → Euc m) (hn : 0<n) {ell v t : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hZ : 1/2≤empiricalWrappedReal U ell v 0) (x : Euc m) :
    let s := Real.toNNReal (wrappedBridgeVariance v t)
    let B := (wrappedScalarUpper ell s)^m
    let Q := wrappedLogGradientUpper m ell s
    let K := 1+2*B*(1+Q)
    |wrappedPayloadRatioReal U ell v t x-1|≤K ∧
      ‖fderiv ℝ (wrappedPayloadRatioReal U ell v t) x‖≤K := by
  intro s B Q K
  let H := empiricalWrappedReal U ell (s:ℝ)
  let a := v/(v+t)
  let A := a • ContinuousLinearMap.id ℝ (Euc m)
  let Z := empiricalWrappedReal U ell v 0
  let D := wrappedPayloadRatioReal U ell v t
  have hsR : 0<wrappedBridgeVariance v t := wrappedBridgeVariance_pos hv ht
  have hs : 0<s := Real.toNNReal_pos.2 hsR
  have hSR : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hsR.le
  have hZ' : 0<Z := lt_of_lt_of_le (by norm_num) hZ
  have hZi : Z⁻¹≤2 := by
    have W := (inv_le_inv₀ hZ' (by norm_num : 0<(1/2:ℝ))).2 hZ
    norm_num at W
    exact W
  have ha : 0≤a := by unfold a; positivity
  have ha' : a≤1 := (div_le_iff₀ (by positivity : 0<v+t)).2 (by linarith)
  have hA : ‖A‖≤1 := by
    unfold A
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact (mul_le_of_le_one_right ha (ContinuousLinearMap.norm_id_le)).trans ha'
  have hB : 0≤B := pow_nonneg (wrappedScalarUpper_nonneg hl s) _
  have hQ : 0≤Q := mul_nonneg (sqrt_nonneg _) (div_nonneg (wrappedDerivativeUpper_nonneg hl _)
    (wrappedScalarLower_pos hl hs).le)
  have hD : D=fun p => H (A p)*Z⁻¹ := by
    funext p
    unfold D A a H Z wrappedPayloadRatioReal wrappedBridgeCenter
    simp only [hSR,smul_apply,ContinuousLinearMap.id_apply,div_eq_mul_inv]
  have hHD := empirical_wrapped_differentiable_in_center hl hs U hn (A x)
  have H' := wrapped_empirical_word_norm_and_derivative U hn hl hs (A x)
  change H (A x)≤B ∧ ‖fderiv ℝ H (A x)‖≤Q*B at H'
  constructor
  · change |D x-1|≤K
    rw [hD]
    have hT : |H (A x)*Z⁻¹-1|≤|H (A x)*Z⁻¹|+|(1:ℝ)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (H (A x)*Z⁻¹) 0 1
    refine hT.trans ?_
    have H₀ : 0≤H (A x) := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (mul_nonneg H₀ (inv_nonneg.2 hZ'.le)),abs_one]
    have H₁ := mul_le_mul H'.1 hZi (inv_nonneg.2 hZ'.le) hB
    change H (A x)*Z⁻¹+1≤1+2*B*(1+Q)
    nlinarith only [H₁,mul_nonneg hB hQ]
  · change ‖fderiv ℝ D x‖≤K
    have hFD : HasFDerivAt D (Z⁻¹ • ((fderiv ℝ H (A x)).comp A)) x := by
      rw [hD]
      exact (hHD.hasFDerivAt.comp x A.hasFDerivAt).mul_const _
    rw [hFD.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hZ'.le)]
    have C := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ H (A x)) A).trans
      (mul_le_of_le_one_right (norm_nonneg _) hA)
    have H₁ := mul_le_mul hZi (C.trans H'.2) (norm_nonneg _) (by norm_num : 0≤(2:ℝ))
    dsimp only [K]
    nlinarith only [H₁,hB]

end
end DiffusionLower.Revision20261203
