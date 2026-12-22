import DiffusionLower.Revision20261203.PreprocessingWrappedBridgeDerivatives
import DiffusionLower.Revision20261203.PreprocessingLabelNoise

/-! Exact Gaussian projection tail for a nonisolated physical label.
Both its actual density gate and its spatial derivative are small.
The competing maximum is the literal maximum over other labels. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000
variable {r : ℕ} {I : Type*} [Fintype I]

def wrappedCompetitorDirection (c : I → Euc r) (j i : I) : Euc r :=
  ‖c i-c j‖⁻¹ • (c i-c j)

omit [Fintype I] in
theorem wrappedCompetitorDirection_norm (c : I → Euc r) {j i : I}
    (h : c i≠c j) : ‖wrappedCompetitorDirection c j i‖=1 := by
  have H : 0<‖c i-c j‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  unfold wrappedCompetitorDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 H.le),inv_mul_cancel₀ H.ne']

def wrappedLabelConeMaximum (c : I → Euc r) (j : I) [DecidableEq I]
    [Nonempty {i : I // i≠j}] : Euc r → ℝ :=
  gaussianHardMaximum (fun i : {i : I // i≠j} => wrappedCompetitorDirection c j i.1)
    (fun i => -⟪wrappedCompetitorDirection c j i.1,c j⟫)

theorem wrappedLabelConeMaximum_ge_projection [DecidableEq I] (c : I → Euc r)
    (j : I) [Nonempty {i : I // i≠j}] {i : I} (hi : i≠j) (y : Euc r) :
    ⟪wrappedCompetitorDirection c j i,y-c j⟫≤wrappedLabelConeMaximum c j y := by
  unfold wrappedLabelConeMaximum
  obtain ⟨k,hk,hm⟩ := gaussianHardMaximum_eq_winner
    (fun i : {i : I // i≠j} => wrappedCompetitorDirection c j i.1)
    (fun i => -⟪wrappedCompetitorDirection c j i.1,c j⟫) y
  rw [hk,inner_sub_right,sub_eq_add_neg]
  exact hm ⟨i,hi⟩

theorem gaussian_hard_max_norm_sub_le {K : ℝ} (_hK : 0≤K) [Nonempty I]
    (u : I → Euc r) (v : I → ℝ) (hU : ∀ i, ‖u i‖≤K) (x y : Euc r) :
    |gaussianHardMaximum u v x-gaussianHardMaximum u v y|≤K*‖x-y‖ := by
  have H (x y : Euc r) :
      gaussianHardMaximum u v x-gaussianHardMaximum u v y≤K*‖x-y‖ := by
    obtain ⟨i,hi,hM⟩ := gaussianHardMaximum_eq_winner u v x
    obtain ⟨j,hj,hN⟩ := gaussianHardMaximum_eq_winner u v y
    calc
      _ ≤ (⟪u i,x⟫+v i)-(⟪u i,y⟫+v i) := by linarith only [hi,hj,hN i]
      _ = ⟪u i,x-y⟫ := by rw [inner_sub_right]; ring
      _ ≤ ‖u i‖*‖x-y‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _)
  rw [abs_le]
  constructor
  · have h := H y x
    rw [norm_sub_rev] at h
    linarith only [h]
  · exact H x y

theorem wrapped_label_cone_lipschitz [DecidableEq I] (c : I → Euc r) (j : I)
    [Nonempty {i : I // i≠j}] (h : ∀ i ≠ j, c i≠c j) (x y : Euc r) :
    |wrappedLabelConeMaximum c j x-wrappedLabelConeMaximum c j y|≤‖x-y‖ := by
  unfold wrappedLabelConeMaximum
  simpa only [one_mul] using gaussian_hard_max_norm_sub_le (r:=r)
    (K:=1) zero_le_one _ _ (fun i : {i : I // i≠j} =>
      (wrappedCompetitorDirection_norm c (h i.1 i.2)).le) x y

omit [Fintype I] in
theorem wrapped_nonisolated_mean_projection (c : I → Euc r) (z : Euc r) (j : I)
    {t : ℝ} (ht : 0<t) (h : ¬ isolatedLabel c z j) :
    ∃ i ≠ j, ‖c i-c j‖/(4*(1+t)) ≤
      ⟪wrappedCompetitorDirection c j i,wrappedLabelBridgeMean (c j) z t-c j⟫ := by
  unfold isolatedLabel at h
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i,hi,?_⟩
  by_cases H : c i=c j
  · simp [wrappedCompetitorDirection,H]
  have hD : 0<‖c i-c j‖ := norm_pos_iff.2 (sub_ne_zero.2 H)
  have hT : 0<1+t := by positivity
  unfold wrappedCompetitorDirection wrappedLabelBridgeMean
  rw [add_sub_cancel_left,real_inner_smul_left,real_inner_smul_right,real_inner_comm (z-c j) (c i-c j)]
  apply (div_le_iff₀ (show 0<4*(1+t) by positivity)).2
  field_simp [hD.ne',hT.ne']
  nlinarith only [h]

theorem wrapped_real_bridge_projection_tail (center z u : Euc r) (hU : ‖u‖=1)
    (S : Euc r → ℝ) (hSm : Measurable S) (hS : ∀ y, ⟪u,y-center⟫≤S y)
    {t v R : ℝ} (ht : 0<t) (hR : 0≤R)
    (hGap : v+R≤⟪u,wrappedLabelBridgeMean center z t-center⟫) :
    (wrappedLabelBridgeLaw center z t).real {y | S y≤v} ≤ exp (-R^2/2) := by
  let s := sqrt (t/(1+t))
  have hs : 0<s := sqrt_pos.2 (by positivity)
  have hs1 : s≤1 := by
    unfold s
    rw [sqrt_le_left zero_le_one]
    exact (div_le_iff₀ (show 0<1+t by positivity)).2 (by linarith)
  let M := wrappedLabelBridgeMean center z t
  rw [wrappedLabelBridgeLaw_eq_map center z ht, map_measureReal_apply (by fun_prop)
    (measurableSet_le hSm measurable_const)]
  have hSub : (fun g : Euc r => M+s • g) ⁻¹' {y | S y≤v} ⊆
      {g | R≤⟪-u,g⟫} := by
    intro g hg
    change S (M+s • g)≤v at hg
    have H := (hS (M+s • g)).trans hg
    rw [show M+s • g-center=(M-center)+s • g by abel,
      inner_add_right,real_inner_smul_right] at H
    have hNeg : 0≤ -⟪u,g⟫ := by
      by_contra! hN
      have hPos := mul_pos hs (show 0<⟪u,g⟫ by linarith)
      change v+R≤⟪u,M-center⟫ at hGap
      linarith only [hGap,H,hPos,hR]
    have hProd := mul_le_of_le_one_left hNeg hs1
    change R ≤ ⟪-u,g⟫
    rw [inner_neg_left]
    change v+R≤⟪u,M-center⟫ at hGap
    linarith only [H,hGap,hProd]
  exact (measureReal_mono hSub).trans
    (stdGaussian_direction_upper_tail (-u) (by simpa only [norm_neg] using hU) hR)

theorem wrapped_nonisolated_gate_value_and_derivative
    [DecidableEq I] (c : I → Euc r) (z : Euc r) (j : I) [Nonempty {i : I // i≠j}]
    (hSep : ∀ i≠j, c i≠c j)
    (χ : ℝ → ℝ) (hχm : Measurable χ) {t L V R : ℝ} (ht : 0<t) (hL : 0≤L)
    (hχ : ∀ x y, |χ x-χ y|≤L*|x-y|) (h0 : ∀ w≤0, χ w=0)
    (h1 : ∀ w≥1, χ w=1) (hχ1 : ∀ w, χ w ∈ Icc 0 1)
    (h : ¬isolatedLabel c z j) (hR : 0≤R)
    (hGap : ∀ i≠j, V+1+R≤‖c i-c j‖/(4*(1+t))) :
    let A := fun y => χ (V-wrappedLabelConeMaximum c j y)
    trueWrappedBridgeGate (c j) z t A≤(1/2)*exp (-R^2/2) ∧
    ‖fderiv ℝ (fun z' => trueWrappedBridgeGate (c j) z' t A) z‖≤
      (L/(2*(1+t)))*exp (-R^2/2) := by
  intro A
  let S := wrappedLabelConeMaximum c j
  let P := wrappedLabelBridgeLaw (c j) z t
  let E := {y : Euc r | S y≤V+1}
  let _ : IsProbabilityMeasure P := physicalShiftGaussian_probability
    (by positivity : 0<t/(1+t)) _
  have hSm : Measurable S := (gaussianHardMaximum_continuous _ _).measurable
  have hE : MeasurableSet E := measurableSet_le hSm measurable_const
  obtain ⟨i,hi,hM⟩ := wrapped_nonisolated_mean_projection c z j ht h
  have H := wrapped_real_bridge_projection_tail (c j) z (wrappedCompetitorDirection c j i)
    (wrappedCompetitorDirection_norm c (hSep i hi)) S hSm (wrappedLabelConeMaximum_ge_projection c j hi)
    ht hR ((hGap i hi).trans hM)
  have hProb : P.real E≤exp (-R^2/2) := H
  constructor
  · have hA : Measurable A := hχm.comp (measurable_const.sub hSm)
    have hI : (∫⁻ y, ENNReal.ofReal (A y/2) ∂P) ≤ ENNReal.ofReal (1/2)*P E := by
      have H : ∀ y, ENNReal.ofReal (A y/2) ≤ E.indicator (fun _ => ENNReal.ofReal (1/2)) y := by
        intro y
        by_cases H : y∈E
        · rw [indicator_of_mem H]
          exact ENNReal.ofReal_le_ofReal (by linarith only [(hχ1 (V-S y)).2])
        · have Hy : V-S y≤0 := by
            have H : ¬S y≤V+1:=H
            linarith only [lt_of_not_ge H]
          rw [indicator_of_notMem H,show A y=0 from h0 _ Hy,zero_div,ENNReal.ofReal_zero]
      exact (lintegral_mono H).trans_eq (lintegral_indicator_const hE _)
    unfold trueWrappedBridgeGate
    change (∫⁻ y, ENNReal.ofReal (A y/2) ∂P).toReal≤_
    have hF : ENNReal.ofReal ((1:ℝ)/2)*P E≠∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    calc
      _ ≤ (ENNReal.ofReal ((1:ℝ)/2)*P E).toReal := ENNReal.toReal_mono hF hI
      _ = (1/2)*P.real E := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),measureReal_def]
      _ ≤ _ := mul_le_mul_of_nonneg_left hProb (by norm_num)
  · have hD := true_wrapped_bridge_gate_threshold_derivative (c j) S hSm
      (wrapped_label_cone_lipschitz c j hSep) χ hχm (V:=V) ht hL hχ h0 h1 hχ1 z
    have hStrip : bridgeThresholdStrip S V⊆E := fun _ h => h.2
    exact hD.trans (mul_le_mul_of_nonneg_left ((measureReal_mono hStrip).trans hProb) (by positivity))

end
end DiffusionLower.Revision20261203
