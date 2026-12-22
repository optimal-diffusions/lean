import DiffusionLower.Revision20261203.PreprocessingWrappedActualWindow
import DiffusionLower.Revision20261203.PreprocessingWrappedBorelGradient
import DiffusionLower.Revision20261203.PreprocessingWrappedSingleVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdOdds

/-! Exact Borel events for simultaneous physical payload/threshold
visibility, with no discretization of query positions. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3700000
variable {r m n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem wrapped_measurableSet_A20Bad {ell v t ρ : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hn : 0<n) (x : Euc m) : MeasurableSet (wrappedA20Bad (n:=n) ell v t ρ x) := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let Z := fun U : Fin n → Fin m → ℝ => empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  have hZ := wrapped_empirical_measurable_at hl hv hn (0:Euc m)
  have hData := wrapped_empirical_measurable_at hl (wrappedBridgeVariance_pos hv ht) hn p
  have hD : Measurable (fun U : Fin n → Fin m → ℝ =>
      wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x) := hData.div hZ
  have hG : Measurable (fun U : Fin n → Fin m → ℝ => weightedAverage W G n U) := by
    unfold weightedAverage
    exact (Finset.measurable_sum _ (fun i _ =>
      ((wrappedWordReal_measurable ell s p).comp (measurable_pi_apply i)).smul
      ((wrappedLogGradient_measurable ell s p).comp (measurable_pi_apply i)))).const_smul ((n:ℝ)⁻¹)
  have hEq (U : Fin n → Fin m → ℝ) :
      ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ =
        (v/(v+t))/Z U * ‖weightedAverage W G n U‖ :=
    wrapped_ratio_phaseDerivative_norm_exact hl hv ht hn U x (wrapped_empirical_real_pos hl hv hn _ U)
  unfold wrappedA20Bad
  simp_rw [hEq]
  exact ((measurableSet_le hD measurable_const).union
    (measurableSet_le (continuous_abs.measurable.comp (hD.sub_const 1)) measurable_const)).inter
      (measurableSet_le ((measurable_const.div hZ).mul hG.norm) measurable_const) |>.compl

theorem wrapped_actual_threshold_gradient_borel
    (c : I → Euc r) (i : I) [Nonempty {j : I // j≠i}] {t : ℝ} (ht : 0<t) (z : Euc r) :
    Measurable (fun V : ℝ =>
      ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t
        (fun g => wrappedCloudActivation (V-wrappedLabelConeMaximum c i g))) z‖) := by
  let P := stdGaussian (Euc r)
  let S := wrappedLabelConeMaximum c i
  let f := fun V : ℝ => fun y : Euc r => trueWrappedBridgeGate (c i) y t
    (fun g => wrappedCloudActivation (V-S g))
  have hC := wrappedCloudActivation_properties.1
  have hS : Measurable S := (gaussianHardMaximum_continuous _ _).measurable
  have hD (V : ℝ) : Differentiable ℝ (f V) :=
    wrapped_true_bridge_gate_differentiable (c i) ht _ (hC.comp (measurable_const.sub hS))
      (fun _ => wrappedCloudActivation_properties.2.2.2.1 _)
  have hEq (p : ℝ × Euc r) :
      f p.1 p.2=(∫⁻ g, ENNReal.ofReal (wrappedCloudActivation
        (p.1-S (wrappedLabelBridgeMean (c i) p.2 t+sqrt (t/(1+t)) • g))/2) ∂P).toReal := by
    let K := fun g : Euc r => ENNReal.ofReal (wrappedCloudActivation (p.1-S g)/2)
    let Y := fun g : Euc r => wrappedLabelBridgeMean (c i) p.2 t+sqrt (t/(1+t)) • g
    have hK : Measurable K := ((hC.comp (measurable_const.sub hS)).div_const 2).ennreal_ofReal
    have hY : Measurable Y := by unfold Y; fun_prop
    change (∫⁻ g, K g ∂wrappedLabelBridgeLaw (c i) p.2 t).toReal =
      (∫⁻ g, K (Y g) ∂P).toReal
    rw [wrappedLabelBridgeLaw_eq_map (c i) p.2 ht,lintegral_map hK hY]
  have hF : Measurable f.uncurry := by
    change Measurable (fun p : ℝ × Euc r => f p.1 p.2)
    simp_rw [hEq]
    apply Measurable.ennreal_toReal
    apply Measurable.lintegral_prod_right
    have hY : Measurable (fun (q : (ℝ × Euc r) × Euc r) =>
        wrappedLabelBridgeMean (c i) q.1.2 t+sqrt (t/(1+t)) • q.2) := by
      unfold wrappedLabelBridgeMean
      fun_prop
    exact ((hC.comp ((measurable_fst.comp measurable_fst).sub (hS.comp hY))).div_const 2).ennreal_ofReal
  have hG := ((wrapped_spatial_grad_measurable_of_joint_borel f hF hD).comp
    (by fun_prop : Measurable (fun V : ℝ => (V,z)))).norm
  have hN (V : ℝ) : ‖gradient (f V) z‖=‖fderiv ℝ (f V) z‖ := by
    unfold gradient
    exact (toDual ℝ (Euc r)).symm.norm_map _
  simp_rw [Function.comp_apply,hN] at hG
  exact hG

theorem wrapped_actual_local_record_visibility
    (c : I → Euc r) [Nonempty I] (i : I) [Nonempty {j : I // j≠i}]
    (hSep : ∀ j≠i,c j≠c i) (ν : Measure (Fin n → Fin m → ℝ)) [IsProbabilityMeasure ν]
    (hn : 0<n)
    {ell v t ρ eps L lo hi B : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (he : 0<eps) (hSize : sqrt t*(4*ρ)≤eps/4)
    (hL : 0≤L) (hLip : ∀ x y, |wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y|)
    (hInt : lo<hi) (hB : 0≤B)
    (hThr : (L/(1+t))*exp (-B^2/(2*(π/2)^2))≤ρ)
    (q : Euc (r+m))
    (hWeight : ‖fderiv ℝ (fun z => wrappedPublicLabelPosterior c z t i) (physicalBlockSplit r m q).1‖≤ρ) :
    let μ := wrappedUniformThresholdLaw lo hi
    let bad := fun p : ℝ × (Fin n → Fin m → ℝ) =>
      wrappedScoreClip t eps (gradient (fun y => log (wrappedLocalRatio c i
        (fun g => wrappedCloudActivation (p.1-wrappedLabelConeMaximum c i g)) p.2 ell v t y)) q)≠0
    (μ.prod ν) {p | bad p} ≤ ENNReal.ofReal (2*(B+3)/(hi-lo))+
      ν (wrappedA20Bad ell v t ρ (physicalBlockSplit r m q).2) := by
  intro μ bad
  let _ : IsProbabilityMeasure μ := wrappedUniformThresholdLaw_probability hInt
  let z := (physicalBlockSplit r m q).1
  let x := (physicalBlockSplit r m q).2
  let Th := fun V => ‖fderiv ℝ (fun y => trueWrappedBridgeGate (c i) y t
    (fun g => wrappedCloudActivation (V-wrappedLabelConeMaximum c i g))) z‖
  let E := {V : ℝ | ρ<Th V}
  let F := wrappedA20Bad (n:=n) ell v t ρ x
  have hE : MeasurableSet E := measurableSet_lt measurable_const (wrapped_actual_threshold_gradient_borel c i ht z)
  have hF : MeasurableSet F := wrapped_measurableSet_A20Bad hl hv ht hn x
  have hSub : {p | bad p}⊆Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' F := by
    intro p hp
    by_contra! H
    have hE' : ¬ρ<Th p.1 := by exact fun W => H (Or.inl W)
    have hF' : p.2∉F := by exact fun W => H (Or.inr W)
    let S := wrappedLabelConeMaximum c i
    let A := fun g => wrappedCloudActivation (p.1-S g)
    have hA : Measurable A := wrappedCloudActivation_properties.1.comp
      (measurable_const.sub (gaussianHardMaximum_continuous _ _).measurable)
    have hB' (g : Euc r) : A g∈Icc 0 1 := wrappedCloudActivation_properties.2.2.2.1 _
    exact hp (actual_wrapped_local_clip_zero_on_good c i A hA hB' p.2 hn hl hv ht hρ hρ1 he
      hSize q hWeight (le_of_not_gt hE') hF')
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
  rw [← Measure.map_apply measurable_fst hE,← Measure.map_apply measurable_snd hF,
    (measurePreserving_fst (μ:=μ) (ν:=ν)).map_eq,(measurePreserving_snd (μ:=μ) (ν:=ν)).map_eq]
  apply add_le_add_left ?_ _
  exact (measure_mono (fun V h => hThr.trans_lt h)).trans
    (wrapped_threshold_derivative_visible_rare c z i hSep wrappedCloudActivation
      wrappedCloudActivation_properties.1 ht hL hLip wrappedCloudActivation_properties.2.1
      wrappedCloudActivation_properties.2.2.1 wrappedCloudActivation_properties.2.2.2.1 hInt hB)

end
end DiffusionLower.Revision20261203
