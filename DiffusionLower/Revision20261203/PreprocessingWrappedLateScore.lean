import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientDerivativeBudget
import DiffusionLower.Revision20261203.PreprocessingWrappedRetentionBorel

/-! Propagate the literal large-variance A.19 tolerance to the full
physical ambient score without a factor for the number of labels. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3400000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_ambient_gate_product_fderiv
    (w a : Euc r → ℝ) (z : Euc r) (hw : DifferentiableAt ℝ w z)
    (ha : DifferentiableAt ℝ a z) :
    ‖fderiv ℝ (fun y => w y*a y) z‖≤ |w z| * ‖fderiv ℝ a z‖+|a z| * ‖fderiv ℝ w z‖ := by
  change ‖fderiv ℝ (w*a) z‖≤_
  rw [(hw.hasFDerivAt.mul ha.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]

theorem true_wrapped_gate_nonnegative_and_atMostHalf (center z : Euc r) {t : ℝ}
    (ht : 0<t) (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1) :
    0≤trueWrappedBridgeGate center z t A ∧ trueWrappedBridgeGate center z t A≤1/2 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold trueWrappedBridgeGate
  have H := (wrapped_label_bridge_gate_masses center z ht A hA hB).1
  exact (ENNReal.toReal_mono (by norm_num : (1/2:ℝ≥0∞)≠∞) H).trans_eq (by norm_num)

theorem actual_wrapped_late_normalized_score_loss
    (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y∈Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0<n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v T t θ R L : ℝ} (hL : 0<ell) (hv : 0<v) (ht : 0<t) (hT : T≤t)
    (hθ : 0≤θ) (hR : 0≤R) (hLR : 0≤L) (hC : ∀ i j, ‖c j-c i‖≤R)
    (hG : ∀ i z, ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (A i)) z‖≤L/(2*(1+t)))
    (hU : ∀ i, U i∈originalWrappedRetentionEvent ell v T θ m (n i))
    (q : Euc (r+m)) :
    sqrt t*‖gradient (fun q' => log (wrappedPhysicalFieldRatio c A n U ell v t q')) q‖≤
      θ*(1+R+L) := by
  let z := (physicalBlockSplit r m q).1
  let x := (physicalBlockSplit r m q).2
  let w (i : I) := fun y : Euc r => wrappedPublicLabelPosterior c y t i
  let a (i : I) := fun y : Euc r => trueWrappedBridgeGate (c i) y t (A i)
  let D (i : I) := wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t
  let f (i : I) := fun q' : Euc (r+m) =>
    (w i (physicalBlockSplit r m q').1*a i (physicalBlockSplit r m q').1)*
      (D i (physicalBlockSplit r m q').2-1)
  have hDiff (i : I) : DifferentiableAt ℝ (w i) z :=
    wrappedPublicLabelPosterior_differentiable c ht i z
  have hAd (i : I) : DifferentiableAt ℝ (a i) z :=
    wrapped_true_bridge_gate_differentiable (c i) ht (A i) (hA i) (hB i) z
  have hDd (i : I) : DifferentiableAt ℝ (D i) x :=
    wrappedPayloadRatioReal_differentiable (wrappedPhaseCloud (U i)) hL (hn i) hv ht x
  have hw0 (i : I) : 0≤w i z := wrappedPublicLabelPosterior_nonnegative c z ht i
  have ha (i : I) : 0≤a i z ∧ a i z≤1/2 :=
    true_wrapped_gate_nonnegative_and_atMostHalf (c i) z ht (A i) (hA i) (hB i)
  have hWd (i : I) : ‖fderiv ℝ (w i) z‖ ≤ w i z*(R/(1+t)) := by
    have H := wrappedPublicLabelPosterior_fderiv_bound c z ht hR i (hC i)
    change ‖fderiv ℝ (w i) z‖≤(w i z/(1+t))*(R*(1-w i z)) at H
    refine H.trans ?_
    calc
      _ ≤ (w i z/(1+t))*R := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hR (show 1-w i z≤1 by linarith only [hw0 i]))
        (div_nonneg (hw0 i) (show 0≤1+t by positivity))
      _ = _ := by ring
  have hAprod (i : I) :
      ‖fderiv ℝ (fun y => w i y*a i y) z‖ ≤ w i z*((L+R)/(2*(1+t))) := by
    refine (wrapped_ambient_gate_product_fderiv (w i) (a i) z (hDiff i) (hAd i)).trans ?_
    rw [abs_of_nonneg (hw0 i),abs_of_nonneg (ha i).1]
    calc
      _ ≤ w i z*(L/(2*(1+t)))+(1/2)*(w i z*(R/(1+t))) :=
        add_le_add (mul_le_mul_of_nonneg_left (hG i z) (hw0 i))
          (mul_le_mul (ha i).2 (hWd i) (norm_nonneg _) (by norm_num))
      _ = _ := by ring_nf
                  rw [show 2+t*2=2*(1+t) by ring,mul_inv,show (2:ℝ)⁻¹=1/2 by norm_num]
                  ring
  have hT₁ : sqrt t/(1+t)≤1 := by
    apply (div_le_iff₀ (show 0<1+t by positivity)).2
    nlinarith only [sq_sqrt ht.le,sq_nonneg (sqrt t-1)]
  have hFD (i : I) : DifferentiableAt ℝ (f i) q ∧
      ‖fderiv ℝ (f i) q‖≤ |w i z*a i z| *‖fderiv ℝ (D i) x‖+
        |D i x-1| *‖fderiv ℝ (fun y => w i y*a i y) z‖ :=
    wrapped_ambient_product_term_fderiv_bound (fun y => w i y*a i y) (D i) q
      ((hDiff i).mul (hAd i)) (hDd i)
  have hEach (i : I) : sqrt t*‖fderiv ℝ (f i) q‖≤w i z*(θ*(1+R+L)/2) := by
    have hE := hU i t hT x
    change |empiricalWrappedReal (wrappedPhaseCloud (U i)) ell v 0-1|+
      |D i x-1|+sqrt t*‖fderiv ℝ (D i) x‖≤θ at hE
    have hVal : |D i x-1|≤θ := by
      linarith only [hE,abs_nonneg (empiricalWrappedReal (wrappedPhaseCloud (U i)) ell v 0-1),
        mul_nonneg (sqrt_nonneg t) (norm_nonneg (fderiv ℝ (D i) x))]
    have hDer : sqrt t*‖fderiv ℝ (D i) x‖≤θ := by
      linarith only [hE,abs_nonneg (D i x-1),
        abs_nonneg (empiricalWrappedReal (wrappedPhaseCloud (U i)) ell v 0-1)]
    refine (mul_le_mul_of_nonneg_left (hFD i).2 (sqrt_nonneg t)).trans ?_
    rw [mul_add,abs_of_nonneg (mul_nonneg (hw0 i) (ha i).1)]
    have h₁ : sqrt t*((w i z*a i z)*‖fderiv ℝ (D i) x‖) ≤ (w i z/2)*θ := by
      rw [show sqrt t*((w i z*a i z)*‖fderiv ℝ (D i) x‖)=
        (w i z*a i z)*(sqrt t*‖fderiv ℝ (D i) x‖) by ring]
      exact mul_le_mul (by simpa [div_eq_mul_inv,one_div] using
        mul_le_mul_of_nonneg_left (ha i).2 (hw0 i)) hDer (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
        (div_nonneg (hw0 i) (by norm_num))
    have h₂ : sqrt t*(|D i x-1| *‖fderiv ℝ (fun y => w i y*a i y) z‖) ≤
        w i z*θ*((L+R)/2) := by
      calc
        _ ≤ sqrt t*(θ*(w i z*((L+R)/(2*(1+t))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hVal (hAprod i) (norm_nonneg _) hθ) (sqrt_nonneg t)
        _ = (w i z*θ*((L+R)/2))*(sqrt t/(1+t)) := by
          field_simp [(show 1+t≠0 by positivity)]
        _ ≤ _ := mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (hw0 i) hθ) (div_nonneg (add_nonneg hLR hR) (by norm_num))) hT₁
    linarith only [h₁,h₂,show w i z/2*θ+w i z*θ*((L+R)/2)=w i z*(θ*(1+R+L)/2) by ring]
  let G := wrappedPhysicalFieldRatio c A n U ell v t
  have hGrad : HasFDerivAt G (∑ i, fderiv ℝ (f i) q) q := by
    let H := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hFD i).1.hasFDerivAt)).const_add 1
    have He : G=fun y => 1+∑ i, f i y := by
      funext y
      unfold G wrappedPhysicalFieldRatio f
      simp only [w,a,D]
    rw [He]
    exact H
  have hfloor : 1/2≤G q :=
    wrapped_span_joint_ratio_floor c A hA hB n hn U hL hv ht z x
  have hPay := wrapped_log_ratio_gradient_norm_le G q hGrad.differentiableAt hfloor
  refine (mul_le_mul_of_nonneg_left hPay (sqrt_nonneg t)).trans ?_
  rw [hGrad.fderiv,show sqrt t*(2*‖∑ i, fderiv ℝ (f i) q‖)=
    2*(sqrt t*‖∑ i,fderiv ℝ (f i) q‖) by ring]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sqrt_nonneg t))
    (by norm_num : 0≤(2:ℝ))).trans
  rw [Finset.mul_sum]
  have H := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) => hEach i)
  apply (mul_le_mul_of_nonneg_left H (by norm_num : 0≤(2:ℝ))).trans
  rw [← Finset.sum_mul,show (∑ i, w i z)=1 from wrappedPublicLabelPosterior_sum c z ht,one_mul]
  linarith

theorem actual_wrapped_late_full_and_single_normalized_score_bounds [DecidableEq I]
    (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y∈Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0<n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v T t θ R L : ℝ} (hL : 0<ell) (hv : 0<v) (ht : 0<t) (hT : T≤t)
    (hθ : 0≤θ) (hR : 0≤R) (hLR : 0≤L) (hC : ∀ i j, ‖c j-c i‖≤R)
    (hG : ∀ i z, ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (A i)) z‖≤L/(2*(1+t)))
    (hU : ∀ i, U i∈originalWrappedRetentionEvent ell v T θ m (n i))
    (q : Euc (r+m)) :
    let cloud := fun j => periodicPayload (wrappedPhaseCloud (U j)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    sqrt t*‖exactScore prior t q-exactScore pubRef t q‖≤θ*(1+R+L) ∧
      ∀ i, sqrt t*‖wrappedSingleLabelCorrection c A n U ell v t q i‖≤θ*(1+R+L) := by
  intro cloud base prior pubRef
  constructor
  · rw [wrapped_actual_ambient_score_correction c A hA hB n hn U hL hv ht q]
    exact actual_wrapped_late_normalized_score_loss c A hA hB n hn U hL hv ht hT hθ hR hLR hC hG hU q
  · intro i
    unfold wrappedSingleLabelCorrection
    apply actual_wrapped_late_normalized_score_loss c (wrappedSingleLabelGate A i) _ _
      n hn U hL hv ht hT hθ hR hLR hC _ hU q
    · intro j
      by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hA,measurable_const]
    · intro j y
      by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hB]
    · intro j z
      by_cases h : j=i
      · simpa only [wrappedSingleLabelGate,h,ite_true] using hG j z
      · simp only [wrappedSingleLabelGate,h,ite_false,trueWrappedBridgeGate_zero,fderiv_const_apply,
          norm_zero]
        positivity

end
end DiffusionLower.Revision20261203
