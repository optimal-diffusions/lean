import DiffusionLower.Revision20261203.PreprocessingWrappedLateScore
import DiffusionLower.Revision20261203.PreprocessingWrappedCompetition

/-! Deterministic early-time deletion of the nonisolated real source terms.
The sum pays public weights, not the number of labels. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped BigOperators ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] {r m : ℕ}
set_option maxHeartbeats 3500000

def wrappedAmbientBookTerm (c : I → Euc r) (A : Euc r → ℝ) (i : I)
    {n : ℕ} (U : Fin n → Fin m → ℝ) (ell v t : ℝ) (q : Euc (r+m)) : ℝ :=
  let p := physicalBlockSplit r m q
  (wrappedPublicLabelPosterior c p.1 t i*trueWrappedBridgeGate (c i) p.1 t A)*
    (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t p.2-1)

omit [DecidableEq I] in
theorem wrapped_ambient_single_book_value_gradient_budget
    (c : I → Euc r) (A : Euc r → ℝ) (i : I) (hA : Measurable A)
    (hB : ∀ y,A y∈Icc 0 1) {n : ℕ} (U : Fin n → Fin m → ℝ) (hn : 0<n)
    {ell v t K R L η : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hK : 0≤K) (hR : 0≤R) (_hL : 0≤L) (hη : 0≤η)
    (hC : ∀ j,‖c j-c i‖≤R) (q : Euc (r+m))
    (hGate : trueWrappedBridgeGate (c i) (physicalBlockSplit r m q).1 t A ≤ η)
    (hGateD : ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t A) (physicalBlockSplit r m q).1‖≤L*η)
    (hPayload : |wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t (physicalBlockSplit r m q).2-1|≤K)
    (hPayloadD : ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t)
      (physicalBlockSplit r m q).2‖≤K) :
    let z := (physicalBlockSplit r m q).1
    let w := wrappedPublicLabelPosterior c z t i
    let f := wrappedAmbientBookTerm c A i U ell v t
    DifferentiableAt ℝ f q ∧ |f q|≤w*η*K ∧ ‖fderiv ℝ f q‖≤w*η*K*(1+L+R) := by
  intro z w f
  let x := (physicalBlockSplit r m q).2
  let W := fun z => wrappedPublicLabelPosterior c z t i
  let a := fun z => trueWrappedBridgeGate (c i) z t A
  let D := wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t
  have hw := wrappedPublicLabelPosterior_differentiable c ht i z
  have ha := wrapped_true_bridge_gate_differentiable (c i) ht A hA hB z
  have hd := wrappedPayloadRatioReal_differentiable (wrappedPhaseCloud U) hl hn hv ht x
  have hw0 : 0≤W z := wrappedPublicLabelPosterior_nonnegative c z ht i
  have ha0 : 0≤a z := ENNReal.toReal_nonneg
  have hw' : ‖fderiv ℝ W z‖≤w*R := by
    have H := wrappedPublicLabelPosterior_fderiv_bound c z ht hR i hC
    change ‖fderiv ℝ W z‖ ≤ (w/(1+t))*(R*(1-w)) at H
    have hDiv : w/(1+t)≤w := div_le_self hw0 (by linarith)
    apply H.trans
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR (by linarith only [hw0]))
      (div_nonneg hw0 (by positivity))).trans (mul_le_mul_of_nonneg_right hDiv hR)
  have hAprod : ‖fderiv ℝ (fun y => W y*a y) z‖≤w*η*(L+R) := by
    refine (wrapped_ambient_gate_product_fderiv W a z hw ha).trans ?_
    rw [abs_of_nonneg hw0,abs_of_nonneg ha0]
    have H := add_le_add (mul_le_mul_of_nonneg_left hGateD hw0)
      (mul_le_mul hGate hw' (norm_nonneg _) hη)
    convert H using 1; ring
  have H := wrapped_ambient_product_term_fderiv_bound (fun y => W y*a y) D q (hw.mul ha) hd
  refine ⟨H.1,?_,H.2.trans ?_⟩
  · change |(W z*a z)*(D x-1)|≤_
    rw [abs_mul,abs_of_nonneg (mul_nonneg hw0 ha0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hGate hw0) hPayload (abs_nonneg _)
      (mul_nonneg hw0 hη)
  · change |W z*a z| *‖fderiv ℝ D x‖+|D x-1| *‖fderiv ℝ (fun y => W y*a y) z‖≤_
    rw [abs_of_nonneg (mul_nonneg hw0 ha0)]
    have HH := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hGate hw0) hPayloadD (norm_nonneg _) (mul_nonneg hw0 hη))
      (mul_le_mul hPayload hAprod (norm_nonneg _) hK)
    unfold W at HH
    convert HH using 1; dsimp only [w]; ring

/-- Pointwise log-score perturbation budget for a physical subset mask. -/
theorem wrapped_ambient_delete_book_terms
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1) (n : I → ℕ) (hn : ∀ i,0<n i)
    (U : (i : I) → Fin (n i) → Fin m → ℝ) (S : Finset I)
    {ell v t K R L η : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hK : 0≤K) (hR : 0≤R) (hL : 0≤L) (hη : 0≤η)
    (hC : ∀ i j,‖c j-c i‖≤R) (q : Euc (r+m))
    (hGate : ∀ i∉S,trueWrappedBridgeGate (c i) (physicalBlockSplit r m q).1 t (A i) ≤ η)
    (hGateD : ∀ i, ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t (A i))
      (physicalBlockSplit r m q).1‖≤L*(if i∈S then 1 else η))
    (hPayload : ∀ i, |wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t (physicalBlockSplit r m q).2-1|≤K)
    (hPayloadD : ∀ i, ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t)
      (physicalBlockSplit r m q).2‖≤K) :
    let F := wrappedPhysicalFieldRatio c A n U ell v t
    let G := wrappedPhysicalFieldRatio c (fun i => if i∈S then A i else fun _ => 0) n U ell v t
    ‖gradient (fun q' => log (F q')) q-gradient (fun q' => log (G q')) q‖ ≤
      2*η*K*(1+L+R)+4*η*K^2*(1+L+R) := by
  intro F G
  let z := (physicalBlockSplit r m q).1
  let f := fun i => wrappedAmbientBookTerm c (A i) i (U i) ell v t
  let w := fun i => wrappedPublicLabelPosterior c z t i
  let B := fun i : I => if i∈S then A i else fun _ => 0
  let ηi := fun i : I => if i∈S then (1:ℝ) else η
  have hηi (i : I) : 0≤ηi i := by unfold ηi; split <;> positivity
  have hyg (i : I) : trueWrappedBridgeGate (c i) z t (A i) ≤ηi i := by
    unfold ηi
    split
    · exact (true_wrapped_gate_nonnegative_and_atMostHalf (c i) z ht (A i) (hA i) (hB i)).2.trans (by norm_num)
    · exact hGate i ‹i∉S›
  have H (i : I) := wrapped_ambient_single_book_value_gradient_budget c (A i) i (hA i) (hB i)
    (U i) (hn i) hl hv ht hK hR hL (hηi i) (hC i) q (hyg i) (hGateD i) (hPayload i) (hPayloadD i)
  have hw (i : I) : 0≤w i := wrappedPublicLabelPosterior_nonnegative c z ht i
  have hsum (S' : Finset I) : ∑ i∈S', w i≤1 := by
    rw [← wrappedPublicLabelPosterior_sum c z ht]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  have hBMeas (i : I) : Measurable (B i) := by unfold B; split <;> first | exact hA i | exact measurable_const
  have hBpos (i : I) (y : Euc r) : B i y∈Icc 0 1 := by unfold B; split <;> first | exact hB i y | norm_num
  have hFeq : F=fun x => 1+∑ i, f i x := rfl
  have hGeq : G=fun x => 1+∑ i∈S, f i x := by
    funext x
    change wrappedPhysicalFieldRatio c B n U ell v t x=_
    unfold wrappedPhysicalFieldRatio f wrappedAmbientBookTerm
    dsimp only
    congr 1
    trans ∑ i∈S, wrappedPublicLabelPosterior c (physicalBlockSplit r m x).1 t i *
      trueWrappedBridgeGate (c i) (physicalBlockSplit r m x).1 t (B i) *
      (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t (physicalBlockSplit r m x).2-1)
    · symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [B,hi,trueWrappedBridgeGate_zero]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [B,hi]
  have hDiff (S' : Finset I) :
      HasFDerivAt (fun x => 1+∑ i∈S', f i x) (∑ i∈S', fderiv ℝ (f i) q) q :=
    (HasFDerivAt.fun_sum (u:=S') (fun i _ => (H i).1.hasFDerivAt)).const_add 1
  have hFD := hDiff Finset.univ
  have hGD := hDiff S
  rw [← hFeq] at hFD
  rw [← hGeq] at hGD
  have hFlo : 1/2≤F q := wrapped_span_joint_ratio_floor c A hA hB n hn U hl hv ht _ _
  have hGlo : 1/2≤G q := wrapped_span_joint_ratio_floor c B hBMeas hBpos n hn U hl hv ht _ _
  have hDE : |F q-G q|≤η*K := by
    rw [hFeq,hGeq,show (1+∑ i, f i q)-(1+∑ i∈S, f i q) =
      (∑ i, f i q)-(∑ i∈S, f i q) by ring,←Finset.sum_compl_add_sum S (fun i => f i q)]
    rw [add_sub_cancel_right]
    calc
      _ ≤ ∑ i∈Sᶜ, |f i q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈Sᶜ, w i*(η*K) := by
        apply Finset.sum_le_sum
        intro i hi
        have H' := (H i).2.1
        change |f i q|≤w i*(ηi i)*K at H'
        rw [show ηi i=η from ite_eq_right (Finset.mem_compl.1 hi),mul_assoc] at H'
        exact H'
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hsum Sᶜ) (mul_nonneg hη hK)
  have hM (S' : Finset I) {b : ℝ} (hb : 0≤b) (hcb : ∀ i∈S',ηi i=b) :
      ‖∑ i∈S', fderiv ℝ (f i) q‖≤b*K*(1+L+R) := by
    calc
      _ ≤ ∑ i∈S', ‖fderiv ℝ (f i) q‖ := norm_sum_le _ _
      _ ≤ ∑ i∈S', w i*(b*K*(1+L+R)) := by
        apply Finset.sum_le_sum
        intro i hi
        have H' := (H i).2.2
        change ‖fderiv ℝ (f i) q‖≤w i*ηi i*K*(1+L+R) at H'
        rw [hcb i hi] at H'
        convert H' using 1; ring
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hsum S') (by positivity : 0≤b*K*(1+L+R))
  have hDd : ‖fderiv ℝ F q-fderiv ℝ G q‖≤η*K*(1+L+R) := by
    rw [hFD.fderiv,hGD.fderiv,←Finset.sum_compl_add_sum S,add_sub_cancel_right]
    exact hM Sᶜ hη (fun i hi => ite_eq_right (Finset.mem_compl.1 hi))
  have hKD : ‖fderiv ℝ G q‖≤K*(1+L+R) := by
    rw [hGD.fderiv]
    simpa only [one_mul] using hM S zero_le_one (fun i hi => ite_eq_left hi)
  have W := wrapped_log_ratio_gradient_change F G q hFD.differentiableAt hGD.differentiableAt hFlo hGlo
  refine W.trans ?_
  have W' := add_le_add (mul_le_mul_of_nonneg_left hDd (by norm_num : (0:ℝ)≤2))
    (mul_le_mul (mul_le_mul_of_nonneg_left hDE (by norm_num : (0:ℝ)≤4)) hKD (norm_nonneg _) (by positivity))
  convert W' using 1; ring

end
end DiffusionLower.Revision20261203
