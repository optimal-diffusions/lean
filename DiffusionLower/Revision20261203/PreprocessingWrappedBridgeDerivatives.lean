import DiffusionLower.Revision20261203.PreprocessingWrappedClippedOracle
import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdRandom

/-! The physical threshold factor in the actual wrapped density is a
Gaussian bridge, not an independent auxiliary gate. The supported-change
bound for its spatial derivative follows directly by taking small
increments of that real bridge expectation. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace DiffusionLower.Revision20261203
noncomputable section
variable {r : ℕ}

theorem trueWrappedBridgeGate_zero (center z : Euc r) (t : ℝ) :
    trueWrappedBridgeGate center z t (fun _ => 0)=0 := by simp [trueWrappedBridgeGate]

theorem wrappedLabelBridgeLaw_eq_map (center z : Euc r) {t : ℝ} (ht : 0<t) :
    wrappedLabelBridgeLaw center z t =
      (stdGaussian (Euc r)).map (fun g => wrappedLabelBridgeMean center z t + sqrt (t/(1+t)) • g) := by
  unfold wrappedLabelBridgeLaw physicalShiftGaussian
  rw [← Ambiguity.smoothed_dirac_eq_withDensity (by positivity : 0<t/(1+t))]
  exact smoothed_dirac _ _

theorem true_wrapped_bridge_gate_exact_expectation (center z : Euc r) {t : ℝ} (ht : 0<t)
    (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1) :
    trueWrappedBridgeGate center z t A =
      (1/2)*∫ g, A (wrappedLabelBridgeMean center z t+sqrt (t/(1+t)) • g) ∂stdGaussian (Euc r) := by
  let P := stdGaussian (Euc r)
  let F := fun g : Euc r => A (wrappedLabelBridgeMean center z t+sqrt (t/(1+t)) • g)
  have hF : Measurable F := hA.comp (by fun_prop : Measurable
    (fun g : Euc r => wrappedLabelBridgeMean center z t+sqrt (t/(1+t)) • g))
  have hInt : Integrable (fun g => F g/2) P :=
    (integrable_const (1:ℝ)).mono' (hF.div_const 2).aestronglyMeasurable
      (Eventually.of_forall fun g => by
        have h := hB (wrappedLabelBridgeMean center z t+sqrt (t/(1+t)) • g)
        change ‖A _/2‖≤(1:ℝ)
        rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h.1])]
        linarith only [h.2])
  unfold trueWrappedBridgeGate
  rw [wrappedLabelBridgeLaw_eq_map center z ht,lintegral_map (hA.div_const 2).ennreal_ofReal (by fun_prop)]
  change (∫⁻ g, ENNReal.ofReal (F g/2) ∂P).toReal=_
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall (fun g => div_nonneg (hB _).1 (by norm_num)))]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun g => div_nonneg (hB _).1 (by norm_num))),integral_div]
  change (∫ g, F g ∂P)/2 = (1/2)*∫ g, F g ∂P
  ring

theorem true_wrapped_bridge_gate_threshold_derivative (center : Euc r)
    (S : Euc r → ℝ) (hSm : Measurable S) (hS : ∀ x y, |S x-S y|≤‖x-y‖)
    (χ : ℝ → ℝ) (hχm : Measurable χ) {t L V : ℝ}
    (ht : 0<t) (hL : 0≤L) (hχ : ∀ x y, |χ x-χ y|≤L*|x-y|)
    (hZero : ∀ w≤0, χ w=0) (hOne : ∀ w≥1, χ w=1)
    (hχ1 : ∀ w, χ w ∈ Icc 0 1) (z : Euc r) :
    let A := fun y => χ (V-S y)
    ‖fderiv ℝ (fun z' => trueWrappedBridgeGate center z' t A) z‖ ≤
      (L/(2*(1+t)))*(wrappedLabelBridgeLaw center z t).real (bridgeThresholdStrip S V) := by
  intro A
  let a := 1/(1+t)
  let s := sqrt (t/(1+t))
  let b := center-a • center
  let S' := fun y => S (b+y)
  let P := stdGaussian (Euc r)
  let M := (fun g : Euc r => a • z+s • g) ⁻¹' bridgeThresholdStrip S' V
  have ha : 0≤a := by unfold a; positivity
  have hSm' : Measurable S' := hSm.comp (by fun_prop)
  have hS' (x y : Euc r) : |S' x-S' y|≤‖x-y‖ := by
    unfold S'
    simpa only [add_sub_add_left_eq_sub] using hS (b+x) (b+y)
  have hm (z' g : Euc r) :
      wrappedLabelBridgeMean center z' t+sqrt (t/(1+t)) • g=b+(a • z'+s • g) := by
    unfold wrappedLabelBridgeMean b s a
    rw [smul_sub]
    abel
  have hA : Measurable A := hχm.comp (measurable_const.sub hSm)
  have hEq (z' : Euc r) : trueWrappedBridgeGate center z' t A =
      (1/2)*trueBridgeThresholdExpected S' χ V a s z' := by
    rw [true_wrapped_bridge_gate_exact_expectation center z' ht A hA (fun _ => hχ1 _)]
    simp only [hm,trueBridgeThresholdExpected,S',A]
  have hProb : P.real M = (wrappedLabelBridgeLaw center z t).real (bridgeThresholdStrip S V) := by
    unfold Measure.real
    rw [wrappedLabelBridgeLaw_eq_map center z ht,Measure.map_apply (by fun_prop)]
    · have H : M = (fun g : Euc r => wrappedLabelBridgeMean center z t + sqrt (t/(1+t)) • g) ⁻¹'
          bridgeThresholdStrip S V := by
        ext g
        simp only [M,Set.mem_preimage,bridgeThresholdStrip,Set.mem_ofPred_eq,hm,S']
      rw [H]
    · exact (measurableSet_le measurable_const hSm).inter (measurableSet_le hSm measurable_const)
  have hC : 0≤(L/(2*(1+t)))*(wrappedLabelBridgeLaw center z t).real (bridgeThresholdStrip S V) :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  apply norm_fderiv_le_of_lip' ℝ hC
  have hne : ∀ᶠ z' in 𝓝 z, a*‖z'-z‖<1 := by
    exact ((continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt.eventually_lt
      continuousAt_const (by simp))
  refine hne.mono ?_
  intro z' hz'
  have H := true_bridge_threshold_expected_lipschitz_local S' hSm' hS' χ hχm (V:=V) (σ:=s) hL ha hχ
    hZero hOne (fun w => by rw [abs_of_nonneg (hχ1 w).1]; exact (hχ1 w).2) z (z'-z) hz'.le
  rw [add_sub_cancel,show (stdGaussian (Euc r)).real
    ((fun g => a • z+s • g) ⁻¹' bridgeThresholdStrip S' V)=P.real M from rfl,hProb] at H
  rw [hEq,hEq,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]
  refine (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq ?_
  unfold a
  field_simp [(show 1+t≠0 by positivity)]

end
end DiffusionLower.Revision20261203
