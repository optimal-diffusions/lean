import DiffusionLower.Revision20261203.PreprocessingWrappedSingleVisibility

/-! The current local event needs a bounded density ratio and a small gradient. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 1200000

def currentWrappedPayloadBad {m n : ℕ} (ell v t ρ : ℝ) (x : Euc m) : Set (Fin n → Fin m → ℝ) :=
  {U | ¬(wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x≤3 ∧
    ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖≤ρ)}

theorem current_wrapped_normalized_good {m n : ℕ} {ell v t ρ : ℝ}
    (hL : 0<ell) (hv : 0<v) (ht : 0<t) (_hρ : 0≤ρ) (hn : 0<n)
    (U : Fin n → Fin m → ℝ) (x : Euc m)
    (hZ : |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1|≤1/4)
    (hH : likelihoodAverage (wrappedWordReal ell (Real.toNNReal (wrappedBridgeVariance v t)) (wrappedBridgeCenter v t x)) n U≤2)
    (hG : ‖weightedAverage (wrappedWordReal ell (Real.toNNReal (wrappedBridgeVariance v t)) (wrappedBridgeCenter v t x))
      (wrappedLogGradient ell (Real.toNNReal (wrappedBridgeVariance v t)) (wrappedBridgeCenter v t x)) n U‖≤ρ/2) :
    U∉currentWrappedPayloadBad ell v t ρ x := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let Z := empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  have hZlow : (3/4:ℝ)≤Z := by have hh := (abs_le.mp hZ).1; dsimp [Z]; linarith
  have hZpos : 0<Z := by linarith
  have hs0 := wrappedBridgeVariance_pos hv ht
  have hs : 0<s := Real.toNNReal_pos.mpr hs0
  have hsEq : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hs0.le
  have hRatio : wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x=
      likelihoodAverage (wrappedWordReal ell s p) n U/Z := by
    change empiricalWrappedReal (wrappedPhaseCloud U) ell (wrappedBridgeVariance v t) p/Z=_
    rw [← hsEq,empirical_wrapped_average_real hL hs hn]
    rfl
  have hc : (v/(v+t))/Z≤2 := by
    apply (div_le_iff₀ hZpos).mpr
    have hh : v/(v+t)≤1 := (div_le_one (add_pos hv ht)).mpr (by linarith)
    linarith
  have hGood : wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x≤3 ∧
      ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖≤ρ := by
    refine ⟨?_,?_⟩
    · rw [hRatio]
      apply (div_le_iff₀ hZpos).mpr
      linarith
    · rw [wrapped_ratio_phaseDerivative_norm_exact hL hv ht hn U x hZpos]
      have hh := mul_le_mul hc hG (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
      linarith
  simpa only [currentWrappedPayloadBad,mem_ofPred_eq,not_not] using hGood

theorem current_wrapped_local_log_gradient_small
    {r m n : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (c : I → Euc r) (i : I) (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀y,A y∈Icc 0 1)
    (U : Fin n → Fin m → ℝ) (hn : 0<n) {ell v t ρ : ℝ}
    (hl : 0<ell) (hv : 0<v) (ht : 0<t) (_hρ : 0≤ρ) (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i) (physicalBlockSplit r m q).1‖≤ρ)
    (hGate : ‖fderiv ℝ (fun z => trueWrappedBridgeGate (c i) z t A) (physicalBlockSplit r m q).1‖≤ρ)
    (hPayload : U∉currentWrappedPayloadBad ell v t ρ (physicalBlockSplit r m q).2) :
    ‖gradient (fun q' => log (wrappedLocalRatio c i A U ell v t q')) q‖≤7*ρ := by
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
    exact Finset.single_le_sum (f:=fun j => wrappedPublicLabelPosterior c z t j)
      (fun j _ => wrappedPublicLabelPosterior_nonnegative c z ht j) (Finset.mem_univ i)
  have haB := true_wrapped_gate_nonnegative_and_atMostHalf (c i) z ht A hA hB
  have hD₀ : 0≤D x := by
    unfold D wrappedPayloadRatioReal empiricalWrappedReal
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp : D x≤3 ∧ ‖fderiv ℝ D x‖≤ρ := by
    simpa only [currentWrappedPayloadBad,mem_ofPred_eq,not_not] using hPayload
  have hDev : |D x-1|≤2 := abs_le.mpr ⟨by linarith,by linarith [hp.1]⟩
  have hwa : 0≤w z*a z ∧ w z*a z≤1/2 :=
    ⟨mul_nonneg hw₀ haB.1,(mul_le_of_le_one_left haB.1 hw₁).trans haB.2⟩
  have hAD : ‖fderiv ℝ (fun y => w y*a y) z‖≤(3/2)*ρ := by
    have H := wrapped_ambient_gate_product_fderiv w a z hw ha
    rw [abs_of_nonneg hw₀,abs_of_nonneg haB.1] at H
    have H₀ := mul_le_mul hw₁ hGate (norm_nonneg _) zero_le_one
    have H₁ := mul_le_mul haB.2 hWeight (norm_nonneg _) (by norm_num)
    linarith
  let G := fun q' : Euc (r+m) =>
    (w (physicalBlockSplit r m q').1*a (physicalBlockSplit r m q').1)*(D (physicalBlockSplit r m q').2-1)
  have hDG := wrapped_ambient_product_term_fderiv_bound (fun y => w y*a y) D q (hw.mul ha) hD
  have hBudget : ‖fderiv ℝ G q‖≤(7/2)*ρ := by
    have H := hDG.2
    rw [abs_of_nonneg hwa.1] at H
    have H₀ := mul_le_mul hwa.2 hp.2 (norm_nonneg _) (by norm_num)
    have H₁ := mul_le_mul hDev hAD (norm_nonneg _) (by norm_num)
    linarith
  have hEq : wrappedLocalRatio c i A U ell v t=fun y => 1+G y := rfl
  rw [hEq]
  have hFloor : 1/2≤1+G q := by
    have H := mul_le_mul_of_nonneg_left (show -1≤D x-1 by linarith) hwa.1
    change 1/2≤1+(w z*a z)*(D x-1)
    linarith [hwa.2]
  have hF : DifferentiableAt ℝ (fun y => 1+G y) q := hDG.1.const_add 1
  refine (wrapped_log_ratio_gradient_norm_le (fun y => 1+G y) q hF hFloor).trans ?_
  rw [fderiv_const_add _]
  linarith

end DiffusionLower.CurrentManuscript
