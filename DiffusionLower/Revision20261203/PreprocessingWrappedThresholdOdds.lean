import DiffusionLower.Revision20261203.PreprocessingWrappedCompetition

/-! Fixed-query exceptional probability of the actual randomized
threshold, for the literal physical label gate. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000

variable {r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem wrapped_threshold_derivative_visible_rare (c : I → Euc r) (z : Euc r)
    (j : I) [Nonempty {i : I // i≠j}] (hSep : ∀ i≠j, c i≠c j)
    (χ : ℝ → ℝ) (hχm : Measurable χ) {t L lo hi B : ℝ}
    (ht : 0<t) (hL : 0≤L) (hχ : ∀ x y, |χ x-χ y|≤L*|x-y|)
    (h0 : ∀ w≤0, χ w=0) (h1 : ∀ w≥1, χ w=1)
    (hχ1 : ∀ w, χ w∈Icc 0 1) (hInt : lo<hi) (hB : 0≤B) :
    let bound := (L/(1+t))*exp (-B^2/(2*(π/2)^2))
    wrappedUniformThresholdLaw lo hi
      {V | bound < ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c j) y t
        (fun g => χ (V-wrappedLabelConeMaximum c j g))) z‖} ≤
      ENNReal.ofReal (2*(B+3)/(hi-lo)) := by
  intro bound
  let J := {i : I // i≠j}
  let S : Euc r → ℝ := wrappedLabelConeMaximum c j
  let a := 1/(1+t)
  let σ := sqrt (t/(1+t))
  let b := c j-a • c j
  let u := fun i : J => wrappedCompetitorDirection c j i.1
  let v := fun i : J => ⟪u i,b-c j⟫
  let P := stdGaussian (Euc r)
  let g := fun x : Euc r => a • z+σ • x
  let F := gaussianHardMaximum u v
  let μ := ∫ x, F (g x) ∂P
  have hσ : 0≤σ := sqrt_nonneg _
  have hσ1 : σ≤1 := by
    unfold σ
    rw [sqrt_le_left zero_le_one]
    exact (div_le_iff₀ (show 0<1+t by positivity)).2 (by linarith)
  have hu (i : J) : ‖σ • u i‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ,
      show ‖u i‖=1 from wrappedCompetitorDirection_norm c (hSep i.1 i.2),mul_one]
    exact hσ1
  have hEq (x : Euc r) : F (g x) = S
      (wrappedLabelBridgeMean (c j) z t+sqrt (t/(1+t)) • x) := by
    have H : wrappedLabelBridgeMean (c j) z t+sqrt (t/(1+t)) • x=b+g x := by
      unfold wrappedLabelBridgeMean b g a σ
      rw [smul_sub]
      abel
    rw [H]
    unfold F S wrappedLabelConeMaximum gaussianHardMaximum
    congr 1
    funext i
    change ⟪u i,g x⟫+⟪u i,b-c j⟫=⟪u i,b+g x⟫ + -⟪u i,c j⟫
    simp only [inner_sub_right,inner_add_right]
    ring
  let β := log (Fintype.card J:ℝ)+1
  have hLog : 0≤log (Fintype.card J:ℝ) := log_nonneg
    (by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty {i : I // i≠j}›)
  have hβ : 0<β := by unfold β; linarith
  have hβ1 : log (Fintype.card J:ℝ)/β≤1 := (div_le_iff₀ hβ).2 (by unfold β; linarith)
  have hSm : Measurable S := (gaussianHardMaximum_continuous _ _).measurable
  have hTail (V : ℝ) (hV : B+3≤|V-μ|) :
      (wrappedLabelBridgeLaw (c j) z t).real (bridgeThresholdStrip S V) ≤
        2*exp (-B^2/(2*(π/2)^2)) := by
    have H := wrapped_bridge_threshold_strip_unexceptional u v a σ z (V:=V) (b:=β)
      (K:=1) (ℓ:=B) hβ (by norm_num) hB hu
      (by change B+log (Fintype.card J:ℝ)/β+2≤|V-μ|; linarith only [hβ1,hV])
    have HE : (fun x : Euc r => wrappedLabelBridgeMean (c j) z t+sqrt (t/(1+t)) • x) ⁻¹'
        bridgeThresholdStrip S V = g ⁻¹' bridgeThresholdStrip F V := by
      ext x
      simp only [mem_preimage,bridgeThresholdStrip,mem_ofPred_eq,hEq]
    have hStrip : MeasurableSet (bridgeThresholdStrip S V) :=
      (measurableSet_le measurable_const hSm).inter (measurableSet_le hSm measurable_const)
    rw [wrappedLabelBridgeLaw_eq_map _ _ ht, map_measureReal_apply (by fun_prop) hStrip,HE]
    have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) H
    simpa only [P,g,F,measureReal_def,one_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (exp_nonneg _)] using H'
  apply (measure_mono ?_).trans (wrapped_uniform_threshold_near_any_mean (w:=B+3) hInt μ)
  intro V hV
  change bound < ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c j) y t
    (fun g => χ (V-S g))) z‖ at hV
  change |V-μ|≤B+3
  by_contra! H
  have H' := (true_wrapped_bridge_gate_threshold_derivative (c j) S hSm
    (wrapped_label_cone_lipschitz c j hSep) χ hχm (V:=V) ht hL hχ h0 h1 hχ1 z).trans
      (mul_le_mul_of_nonneg_left (hTail V H.le) (by positivity))
  have h' : (L/(2*(1+t)))*(2*exp (-B^2/(2*(π/2)^2)))=bound := by
    unfold bound
    field_simp [(show 1+t≠0 by positivity)]
  rw [h'] at H'
  exact (not_lt_of_ge H') hV

end
end DiffusionLower.Revision20261203
