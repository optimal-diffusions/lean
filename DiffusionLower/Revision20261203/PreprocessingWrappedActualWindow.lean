import DiffusionLower.Revision20261203.PreprocessingWrappedEarlyOracle

/-! The actual hard competition gate and its early/late normalized
score oracle. Scalar numerical scale inequalities are separate from
the physical pointwise result. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000

def wrappedCloudActivation (x : ℝ) : ℝ := Dense.cutoff (1+x)

theorem wrappedCloudActivation_properties :
    Measurable wrappedCloudActivation ∧
      (∀ x≤0, wrappedCloudActivation x=0) ∧
      (∀ x≥1, wrappedCloudActivation x=1) ∧
      (∀ x, wrappedCloudActivation x∈Icc 0 1) ∧
      ∃ L : ℝ, 0≤L ∧ ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y| := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold wrappedCloudActivation
    exact Dense.contDiff_cutoff.continuous.measurable.comp (by fun_prop)
  · intro x hx
    exact Dense.cutoff_of_le_one (by linarith)
  · intro x hx
    exact Dense.cutoff_of_two_le (by linarith)
  · intro x
    exact ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
  · obtain ⟨L,hL,h⟩ := Dense.exists_bound_deriv_cutoff
    refine ⟨L,hL,fun x y => ?_⟩
    have H (x y : ℝ) : ‖Dense.cutoff x-Dense.cutoff y‖≤L*‖x-y‖ :=
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => Dense.contDiff_cutoff.differentiable (by norm_num) u)
        (fun u _ => h u) (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs,wrappedCloudActivation,add_sub_add_left_eq_sub] using H (1+x) (1+y)

variable {I : Type*} [Fintype I] [DecidableEq I] {r m : ℕ}
variable [∀ j : I, Nonempty {i : I // i≠j}]

def wrappedActualManuscriptGate (c : I → Euc r) (V : I → ℝ) (i : I) (y : Euc r) : ℝ :=
  wrappedCloudActivation (V i-wrappedLabelConeMaximum c i y)

theorem wrapped_actual_manuscript_gate_measurable (c : I → Euc r) (V : I → ℝ) (i : I) :
    Measurable (wrappedActualManuscriptGate c V i) :=
  wrappedCloudActivation_properties.1.comp
    (measurable_const.sub (gaussianHardMaximum_continuous _ _).measurable)

theorem wrapped_actual_manuscript_gate_range (c : I → Euc r) (V : I → ℝ) (i : I) (y : Euc r) :
    wrappedActualManuscriptGate c V i y∈Icc 0 1 :=
  wrappedCloudActivation_properties.2.2.2.1 _

theorem wrapped_actual_manuscript_bridge_global_derivative
    (c : I → Euc r) (V : I → ℝ) (hSep : ∀ i j,i≠j→c i≠c j)
    {t L : ℝ} (ht : 0<t) (hL : 0≤L)
    (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (i : I) (z : Euc r) :
    ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (wrappedActualManuscriptGate c V i)) z‖≤
      L/(2*(1+t)) := by
  let A := wrappedActualManuscriptGate c V i
  let S := wrappedLabelConeMaximum c i
  have H := true_wrapped_bridge_gate_threshold_derivative (c i) S
    (gaussianHardMaximum_continuous _ _).measurable (wrapped_label_cone_lipschitz c i (fun j hj => hSep j i hj))
    wrappedCloudActivation wrappedCloudActivation_properties.1 ht hL hLip
    wrappedCloudActivation_properties.2.1 wrappedCloudActivation_properties.2.2.1
    wrappedCloudActivation_properties.2.2.2.1 z (V:=V i)
  change ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t A) z‖≤
    (L/(2*(1+t)))*(wrappedLabelBridgeLaw (c i) z t).real (bridgeThresholdStrip S (V i)) at H
  let _ : IsProbabilityMeasure (wrappedLabelBridgeLaw (c i) z t) :=
    physicalShiftGaussian_probability (by positivity : 0<t/(1+t)) _
  have hP : (wrappedLabelBridgeLaw (c i) z t).real (bridgeThresholdStrip S (V i))≤1 := by
    rw [measureReal_def]
    have W : wrappedLabelBridgeLaw (c i) z t (bridgeThresholdStrip S (V i))≤1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top W
  exact H.trans (mul_le_of_le_one_right (by positivity) hP)

/-- The oracle is exactly the real full manuscript score construction,
after the literal Gaussian-gated source and physical clipped correction
are instantiated. The stated deterministic scalar inequalities suffice. -/
theorem actual_wrapped_all_scale_normalized_pointwise_accuracy [Nonempty I]
    (c : I → Euc r) (V : I → ℝ) (n : I → ℕ) (hn : ∀ i,0<n i)
    (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v T t eps K R L b θ a : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (ht : 1≤t) (he : 0<eps) (hK : 0≤K) (hR : 0≤R) (hL : 0≤L) (hb : 0<b)
    (hθ : 0≤θ) (ha : 0≤a)
    (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hC : ∀ i j,‖c j-c i‖≤R) (q : Euc (r+m))
    (hSep : ∀ i j,i≠j → b≤‖c i-c j‖^2)
    (hW : t≤T → (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4)
    (hGap : t≤T → ∀ i j,j≠i → V i+1+a≤‖c j-c i‖/(4*(1+t)))
    (hPayload : t≤T → ∀ i, |wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t (physicalBlockSplit r m q).2-1|≤K)
    (hPayloadD : t≤T → ∀ i, ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t)
      (physicalBlockSplit r m q).2‖≤K)
    (hU : ∀ i, U i∈originalWrappedRetentionEvent ell v T θ m (n i))
    (hLateBudget : θ*(1+R+L)≤eps/2)
    (hEarlyBudget : t≤T → sqrt t*(exp (-a^2/2)*K*(1+L+R)+2*exp (-a^2/2)*K^2*(1+L+R))≤eps/2) :
    let A := wrappedActualManuscriptGate c V
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    let pub := exactScore pubRef
    sqrt t*‖wrappedClippedOracle pub c A n U ell v T eps Finset.univ t q-exactScore prior t q‖≤eps := by
  intro A cloud base prior pubRef pub
  have ht' : 0<t := by linarith
  have hSep' (i j : I) (h : i≠j) : c i≠c j := by
    intro H
    have W := hSep i j h
    simp [H] at W
    linarith only [W,hb]
  have hA := wrapped_actual_manuscript_gate_measurable c V
  have hB := wrapped_actual_manuscript_gate_range c V
  have hGlobal := wrapped_actual_manuscript_bridge_global_derivative c V hSep' ht' hL hLip
  apply wrapped_clipped_oracle_normalized_error pub (exactScore prior) c A n U ell v hT ht he q
  · intro hT'
    let η := (1/2)*exp (-a^2/2)
    let z := (physicalBlockSplit r m q).1
    have hTail (i : I) (hi : ¬isolatedLabel c z i) :
        trueWrappedBridgeGate (c i) z t (A i)≤η ∧
        ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (A i)) z‖≤
          (L/(2*(1+t)))*exp (-a^2/2) :=
      wrapped_nonisolated_gate_value_and_derivative c z i (fun j hj => hSep' j i hj)
        wrappedCloudActivation wrappedCloudActivation_properties.1 ht' hL hLip
        wrappedCloudActivation_properties.2.1 wrappedCloudActivation_properties.2.2.1
        wrappedCloudActivation_properties.2.2.2.1 hi ha (hGap hT' i)
    have hNum : L/(2*(1+t))≤L/2 := by
      rw [div_mul_eq_div_div]
      exact div_le_self (by positivity) (by linarith)
    have hAbsD (i : I) : ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (A i)) z‖≤L :=
      (hGlobal i z).trans (hNum.trans (by linarith only [hL]))
    have hSmallD (i : I) (hi : ¬isolatedLabel c z i) :
        ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t (A i)) z‖≤L*η := by
      refine (hTail i hi).2.trans ?_
      calc
        _ ≤ (L/2)*exp (-a^2/2) := mul_le_mul_of_nonneg_right hNum (exp_nonneg _)
        _ = _ := by unfold η; ring
    have H := wrapped_early_true_log_score_competition c A hA hB n hn U hl hv ht'
      hK hR hL (by unfold η; positivity) hb hC q hSep (hW hT')
      (fun i hi => (hTail i hi).1) hAbsD hSmallD (hPayload hT') (hPayloadD hT')
    have hBudget : sqrt t*(2*η*K*(1+L+R)+4*η*K^2*(1+L+R))≤eps/2 := by
      convert hEarlyBudget hT' using 1
      unfold η
      ring
    rcases H with ⟨i,hi,hP⟩ | ⟨hF,hG⟩
    · exact Or.inl ⟨i,hi,(mul_le_mul_of_nonneg_left hP (sqrt_nonneg _)).trans hBudget⟩
    · exact Or.inr ⟨(mul_le_mul_of_nonneg_left hF (sqrt_nonneg _)).trans hBudget,
          fun i => (mul_le_mul_of_nonneg_left (hG i) (sqrt_nonneg _)).trans hBudget⟩
  · intro H
    have W := actual_wrapped_late_full_and_single_normalized_score_bounds c A hA hB n hn U
      hl hv ht' H.le hθ hR hL hC hGlobal hU q
    exact ⟨W.1.trans hLateBudget,fun i => (W.2 i).trans hLateBudget⟩

end
end DiffusionLower.Revision20261203
