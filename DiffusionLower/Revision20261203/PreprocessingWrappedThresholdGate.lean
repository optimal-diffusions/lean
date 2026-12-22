import DiffusionLower.Revision20261203.PreprocessingGaussianCenteredMGF

/-! The wrapped label gate varies only when the actual Gaussian bridge
falls within its fixed threshold margin. Neither the hidden label's
public selector nor its masked oracle needs the hidden threshold mean. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {r : ℕ}

def bridgeThresholdStrip (S : Euc r → ℝ) (V : ℝ) : Set (Euc r) :=
  {y | V-2≤S y ∧ S y≤V+1}

theorem bridge_threshold_gate_local_difference (S : Euc r → ℝ)
    (hS : ∀ x y, |S x-S y|≤‖x-y‖) (χ : ℝ → ℝ) {L V : ℝ}
    (hL : 0≤L) (hχ : ∀ x y, |χ x-χ y|≤L*|x-y|)
    (hZero : ∀ w≤0, χ w=0) (hOne : ∀ w≥1, χ w=1)
    (x u : Euc r) (hu : ‖u‖≤1) :
    |χ (V-S (x+u))-χ (V-S x)|≤
      (bridgeThresholdStrip S V).indicator (fun _ => L*‖u‖) x := by
  classical
  have hMove : |S (x+u)-S x|≤‖u‖ := by simpa using hS (x+u) x
  by_cases hX : x∈bridgeThresholdStrip S V
  · rw [indicator_of_mem hX]
    refine (hχ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [show V-S (x+u)-(V-S x)=-(S (x+u)-S x) by ring,abs_neg]
    exact hMove
  · rw [indicator_of_notMem hX]
    have hBad : S x<V-2 ∨ V+1<S x := by
      change ¬(V-2≤S x ∧ S x≤V+1) at hX
      push Not at hX
      exact or_iff_not_imp_left.2 (fun h => hX (by linarith))
    rcases hBad with hd | hd
    · have hNew : 1≤V-S (x+u) := by linarith only [(abs_le.1 hMove).2,hd,hu]
      have hOld : 1≤V-S x := by linarith only [hd]
      rw [hOne _ hNew,hOne _ hOld,sub_self,abs_zero]
    · have hNew : V-S (x+u)≤0 := by linarith only [(abs_le.1 hMove).1,hd,hu]
      have hOld : V-S x≤0 := by linarith only [hd]
      rw [hZero _ hNew,hZero _ hOld,sub_self,abs_zero]

def trueBridgeThresholdExpected (S : Euc r → ℝ) (χ : ℝ → ℝ)
    (V a σ : ℝ) (z : Euc r) : ℝ :=
  ∫ g, χ (V-S (a • z+σ • g)) ∂stdGaussian (Euc r)

theorem true_bridge_threshold_expected_lipschitz_local (S : Euc r → ℝ) (hSm : Measurable S)
    (hS : ∀ x y, |S x-S y|≤‖x-y‖) (χ : ℝ → ℝ) (hχm : Measurable χ)
    {L V a σ : ℝ} (hL : 0≤L) (ha : 0≤a) (hχ : ∀ x y, |χ x-χ y|≤L*|x-y|)
    (hZero : ∀ w≤0, χ w=0) (hOne : ∀ w≥1, χ w=1)
    (hχ1 : ∀ w, |χ w|≤1) (z u : Euc r) (hu : a*‖u‖≤1) :
    |trueBridgeThresholdExpected S χ V a σ (z+u) - trueBridgeThresholdExpected S χ V a σ z|≤
      (L*a*‖u‖)*(stdGaussian (Euc r)).real
        ((fun g => a • z+σ • g) ⁻¹' bridgeThresholdStrip S V) := by
  classical
  let G := stdGaussian (Euc r)
  let F := fun z g : Euc r => χ (V-S (a • z+σ • g))
  let M := (fun g : Euc r => a • z+σ • g) ⁻¹' bridgeThresholdStrip S V
  let B := L*a*‖u‖
  have hM : MeasurableSet M := (((measurableSet_le measurable_const hSm).inter
    (measurableSet_le hSm measurable_const))).preimage (by fun_prop)
  have hF (w : Euc r) : Measurable (F w) := by
    exact hχm.comp (measurable_const.sub (hSm.comp (by fun_prop)))
  have hInt (w : Euc r) : Integrable (F w) G :=
    (integrable_const (1:ℝ)).mono' (hF w).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun g => hχ1 _))
  have hB : Integrable (M.indicator (fun _ : Euc r => B)) G := (integrable_const B).indicator hM
  have hIn (g : Euc r) : |F (z+u) g-F z g|≤M.indicator (fun _ => B) g := by
    have h'u : ‖a • u‖≤1 := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] using hu
    have h := bridge_threshold_gate_local_difference S hS χ (V:=V) hL hχ hZero hOne (a • z+σ • g) (a • u) h'u
    have H : a • (z+u)+σ • g=(a • z+σ • g)+a • u := by rw [smul_add]; abel
    unfold F
    rw [H]
    simpa only [indicator_apply, M, mem_preimage,B,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,mul_assoc] using h
  change |(∫ g, F (z+u) g ∂G)-(∫ g, F z g ∂G)|≤_
  rw [← integral_sub (hInt _) (hInt _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hn : ∀ᵐ g : Euc r ∂G, ‖F (z+u) g-F z g‖≤M.indicator (fun _ => B) g :=
    Filter.Eventually.of_forall (fun g => by rw [Real.norm_eq_abs]; exact hIn g)
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hB hn
  refine h.trans_eq ?_
  rw [integral_indicator hM,integral_const,smul_eq_mul,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

end
end DiffusionLower.Revision20261203
