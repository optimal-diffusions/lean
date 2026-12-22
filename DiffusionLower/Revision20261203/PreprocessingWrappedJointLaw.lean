import DiffusionLower.Revision20261203.PreprocessingWrappedNormalizedVisibility
import DiffusionLower.Revision20261203.PreprocessingPhysicalBlocks

/-! Actual positive label--payload measure used by the wrapped
construction. Its noisy law retains the true Gaussian-bridge gate,
rather than treating noisy label and payload as independent. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r m : ℕ}

def wrappedGatedLabelPayload (center : Euc r) (A : Euc r → ℝ)
    (cloud base : Measure (Euc m)) : Measure (Euc r × Euc m) :=
  ((physicalShiftGaussian 1 center).withDensity (fun y => ENNReal.ofReal (A y/2))).prod cloud +
    ((physicalShiftGaussian 1 center).withDensity (fun y => ENNReal.ofReal (1-A y/2))).prod base

theorem wrappedGatedLabelPayload_probability (center : Euc r) (A : Euc r → ℝ)
    (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1)
    (cloud base : Measure (Euc m)) [IsProbabilityMeasure cloud] [IsProbabilityMeasure base] :
    IsProbabilityMeasure (wrappedGatedLabelPayload center A cloud base) := by
  let mu := physicalShiftGaussian 1 center
  let _ : IsProbabilityMeasure mu := physicalShiftGaussian_probability (by norm_num) center
  let f := fun y => ENNReal.ofReal (A y/2)
  let g := fun y => ENNReal.ofReal (1-A y/2)
  have hf : Measurable f := (hA.div_const 2).ennreal_ofReal
  have hg : Measurable g := ((hA.div_const 2).const_sub 1).ennreal_ofReal
  constructor
  change ((mu.withDensity f).prod cloud+(mu.withDensity g).prod base) univ = 1
  rw [Measure.add_apply,← univ_prod_univ,Measure.prod_prod,Measure.prod_prod,
      measure_univ (μ:=cloud),measure_univ (μ:=base),mul_one,mul_one,withDensity_apply _ MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← lintegral_add_left hf]
  have he (y : Euc r) : f y+g y=1 := by
    unfold f g
    rw [← ENNReal.ofReal_add (by linarith [(hB y).1]) (by linarith [(hB y).2])]
    simp
  simp_rw [he,lintegral_const,measure_univ,mul_one]

def wrappedPosHeat {d : ℕ} (mu : Measure (Euc d)) (t : ℝ) (x : Euc d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (gaussianKernel d t (x-y)) ∂mu

def wrappedLabelBridgeMean {r : ℕ} (center z : Euc r) (t : ℝ) : Euc r :=
  center+(1/(1+t)) • (z-center)

def wrappedLabelBridgeLaw {r : ℕ} (center z : Euc r) (t : ℝ) : Measure (Euc r) :=
  physicalShiftGaussian (t/(1+t)) (wrappedLabelBridgeMean center z t)

theorem actual_wrapped_weighted_label_bridge (center z : Euc r)
    {t : ℝ} (ht : 0 < t) (f : Euc r → ℝ≥0∞) (hf : Measurable f) :
    wrappedPosHeat ((physicalShiftGaussian 1 center).withDensity f) t z =
      ENNReal.ofReal (gaussianKernel r (1+t) (z-center)) *
      ∫⁻ y, f y ∂wrappedLabelBridgeLaw center z t := by
  let a := fun y => ENNReal.ofReal (gaussianKernel r 1 (y-center))
  let b := fun y => ENNReal.ofReal (gaussianKernel r t (z-y))
  let c := fun y => ENNReal.ofReal (gaussianKernel r (t/(1+t)) (y-wrappedLabelBridgeMean center z t))
  have ha : Measurable a := by unfold a gaussianKernel; fun_prop
  have hb : Measurable b := by unfold b gaussianKernel; fun_prop
  have hc : Measurable c := by unfold c wrappedLabelBridgeMean gaussianKernel; fun_prop
  let o := ENNReal.ofReal (gaussianKernel r (1+t) (z-center))
  have H (y : Euc r) : a y*b y=o*c y := by
    unfold a b o c
    rw [← ENNReal.ofReal_mul (gaussianKernel_pos (by norm_num : (0:ℝ)<1) _).le,
      ← ENNReal.ofReal_mul (gaussianKernel_pos (by positivity : 0<1+t) _).le]
    have K := wrapped_gaussian_kernel_product (m:=r) (v:=1) (t:=t) (by norm_num) ht
      (z-center) (y-center)
    unfold wrappedBridgeVariance wrappedBridgeCenter at K
    simp only [one_mul,sub_sub_sub_cancel_right] at K
    rw [show y-wrappedLabelBridgeMean center z t=(y-center)-(1/(1+t)) • (z-center) by
      unfold wrappedLabelBridgeMean
      abel]
    exact congrArg ENNReal.ofReal K
  change (∫⁻ y, b y ∂(volume.withDensity a).withDensity f) =
    o*(∫⁻ y, f y ∂volume.withDensity c)
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hb,
    lintegral_withDensity_eq_lintegral_mul _ ha (hf.mul hb),
    lintegral_withDensity_eq_lintegral_mul _ hc hf,
    ← lintegral_const_mul _ (hc.mul hf)]
  apply lintegral_congr
  intro y
  change a y*(f y*b y)=o*(c y*f y)
  rw [mul_left_comm, H]
  ac_rfl

theorem wrapped_gated_row_smoothed_joint (center z : Euc r) (x : Euc m)
    {t : ℝ} (ht : 0 < t) (A : Euc r → ℝ) (hA : Measurable A)
    (cloud base : Measure (Euc m)) [IsProbabilityMeasure cloud] [IsProbabilityMeasure base] :
    wrappedPosHeat ((wrappedGatedLabelPayload center A cloud base).map (physicalBlockSplit r m).symm)
      t ((physicalBlockSplit r m).symm (z,x)) =
      ENNReal.ofReal (gaussianKernel r (1+t) (z-center)) *
        ((∫⁻ y, ENNReal.ofReal (A y/2) ∂wrappedLabelBridgeLaw center z t)*wrappedPosHeat cloud t x +
          (∫⁻ y, ENNReal.ofReal (1-A y/2) ∂wrappedLabelBridgeLaw center z t)*wrappedPosHeat base t x) := by
  let e := physicalBlockSplit r m
  let mu := physicalShiftGaussian 1 center
  let f := fun y => ENNReal.ofReal (A y/2)
  let g := fun y => ENNReal.ofReal (1-A y/2)
  have hf : Measurable f := (hA.div_const 2).ennreal_ofReal
  have hg : Measurable g := ((hA.div_const 2).const_sub 1).ennreal_ofReal
  let k := fun y : Euc r => ENNReal.ofReal (gaussianKernel r t (z-y))
  let l := fun y : Euc m => ENNReal.ofReal (gaussianKernel m t (x-y))
  have hk : Measurable k := by unfold k gaussianKernel; fun_prop
  have hl : Measurable l := by unfold l gaussianKernel; fun_prop
  have hSplit (y : Euc r × Euc m) :
      ENNReal.ofReal (gaussianKernel (r+m) t (e.symm (z,x)-e.symm y)) = k y.1*l y.2 := by
    unfold k l
    rw [← ENNReal.ofReal_mul (gaussianKernel_pos ht _).le,
      gaussianKernel_physicalBlockSplit ht]
    simp [e]
  have hMap : Measurable (fun y : Euc (r+m) =>
      ENNReal.ofReal (gaussianKernel (r+m) t (e.symm (z,x)-y))) := by unfold gaussianKernel; fun_prop
  change (∫⁻ y, ENNReal.ofReal (gaussianKernel (r+m) t (e.symm (z,x)-y)) ∂
      (((mu.withDensity f).prod cloud+(mu.withDensity g).prod base).map e.symm)) = _
  rw [lintegral_map hMap e.symm.continuous.measurable]
  simp_rw [hSplit]
  rw [lintegral_add_measure,lintegral_prod_mul hk.aemeasurable hl.aemeasurable,
    lintegral_prod_mul hk.aemeasurable hl.aemeasurable]
  change wrappedPosHeat (mu.withDensity f) t z * wrappedPosHeat cloud t x +
    wrappedPosHeat (mu.withDensity g) t z * wrappedPosHeat base t x = _
  rw [actual_wrapped_weighted_label_bridge center z ht f hf,
    actual_wrapped_weighted_label_bridge center z ht g hg, mul_add]
  simp only [mul_assoc,f,g]

theorem wrappedPosHeat_gaussian (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (x : Euc m) :
    wrappedPosHeat (physicalShiftGaussian v 0) t x = ENNReal.ofReal (gaussianKernel m (v+t) x) := by
  unfold wrappedPosHeat physicalShiftGaussian
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianKernel; fun_prop)
    (by unfold gaussianKernel; fun_prop)]
  simp only [Pi.mul_apply,sub_zero]
  simpa only [sub_zero] using bridge_kernel_lintegral hv ht x 0

theorem wrappedPosHeat_ne_top {d : ℕ} (mu : Measure (Euc d)) [IsProbabilityMeasure mu]
    {t : ℝ} (ht : 0 < t) (x : Euc d) : wrappedPosHeat mu t x ≠ ∞ := by
  have H : wrappedPosHeat mu t x ≤ ENNReal.ofReal (gaussianKernel d t 0) := by
    unfold wrappedPosHeat
    calc
      _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (gaussianKernel d t 0) ∂mu := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        unfold gaussianKernel
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply exp_le_exp.2
        have H : -‖x-y‖^2/(2*t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        simpa using H
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top H

theorem wrapped_label_bridge_gate_masses (center z : Euc r) {t : ℝ} (ht : 0 < t)
    (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1) :
    let f := ∫⁻ y, ENNReal.ofReal (A y/2) ∂wrappedLabelBridgeLaw center z t
    let g := ∫⁻ y, ENNReal.ofReal (1-A y/2) ∂wrappedLabelBridgeLaw center z t
    f ≤ 1/2 ∧ f+g=1 := by
  intro f g
  let P := wrappedLabelBridgeLaw center z t
  let _ : IsProbabilityMeasure P :=
    physicalShiftGaussian_probability (by positivity : 0<t/(1+t)) _
  constructor
  · change (∫⁻ y, ENNReal.ofReal (A y/2) ∂P) ≤ _
    calc
      _ ≤ ∫⁻ _ : Euc r, (1/2:ℝ≥0∞) ∂P := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (A y/2) ≤ _
        rw [← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [(hB y).2])
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  · change (∫⁻ y, ENNReal.ofReal (A y/2) ∂P)+(∫⁻ y, ENNReal.ofReal (1-A y/2) ∂P)=_
    rw [← lintegral_add_left (hA.div_const 2).ennreal_ofReal]
    have H (y : Euc r) : ENNReal.ofReal (A y/2)+ENNReal.ofReal (1-A y/2)=1 := by
      rw [← ENNReal.ofReal_add (by linarith [(hB y).1]) (by linarith [(hB y).2])]
      simp
    simp_rw [H,lintegral_const,measure_univ,mul_one]

def trueWrappedBridgeGate {r : ℕ} (center z : Euc r) (t : ℝ) (A : Euc r → ℝ) : ℝ :=
  (∫⁻ y, ENNReal.ofReal (A y/2) ∂wrappedLabelBridgeLaw center z t).toReal

theorem wrapped_gated_periodic_row_smoothed_ratio (center z : Euc r) (x : Euc m)
    {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (U : Fin n → Fin m → ℝ)
    (hn : 0 < n) (A : Euc r → ℝ) (hA : Measurable A) (hB : ∀ y, A y ∈ Icc 0 1) :
    let cloud := periodicPayload (wrappedPhaseCloud U) ell v
    let base := physicalShiftGaussian v 0
    let prior := wrappedGatedLabelPayload center A cloud base
    (wrappedPosHeat (prior.map (physicalBlockSplit r m).symm)
      t ((physicalBlockSplit r m).symm (z,x))).toReal =
      gaussianKernel r (1+t) (z-center)*gaussianKernel m (v+t) x*
        (1+trueWrappedBridgeGate center z t A*(wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x-1)) := by
  intro cloud base prior
  let sn := Real.toNNReal v
  have hsnEq : (sn:ℝ)=v := Real.coe_toNNReal _ hv.le
  have hsn : 0 < sn := by exact_mod_cast hsnEq ▸ hv
  have hN : empiricalWrappedKernel (wrappedPhaseCloud U) ell v 0 ≠ ∞ := by
    rw [← hsnEq]
    exact empirical_wrapped_ne_top hL hsn hn _
  have hP : 0<empiricalWrappedReal (wrappedPhaseCloud U) ell v 0 := by
    rw [← hsnEq,empirical_wrapped_average_real hL hsn hn]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) (Finset.sum_pos
      (fun i _ => wrappedWordReal_pos hL hsn _ (U i)) (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩))
  have hNZ : empiricalWrappedKernel (wrappedPhaseCloud U) ell v 0≠0 := by
    intro H
    simp [empiricalWrappedReal,H] at hP
  let _ : IsProbabilityMeasure cloud := periodicPayload_probability _ _ _ hNZ hN
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv 0
  let f := ∫⁻ y, ENNReal.ofReal (A y/2) ∂wrappedLabelBridgeLaw center z t
  let g := ∫⁻ y, ENNReal.ofReal (1-A y/2) ∂wrappedLabelBridgeLaw center z t
  have hFG : f≤1/2 ∧ f+g=1 := wrapped_label_bridge_gate_masses center z ht A hA hB
  have hf : f≠∞ := ne_top_of_le_ne_top (by norm_num) hFG.1
  have hg : g≠∞ := by intro H; simp [H] at hFG
  have h1 := congrArg ENNReal.toReal hFG.2
  rw [ENNReal.toReal_add hf hg,ENNReal.toReal_one] at h1
  have hb : (wrappedPosHeat base t x).toReal = gaussianKernel m (v+t) x := by
    unfold base
    rw [wrappedPosHeat_gaussian v t hv ht x,ENNReal.toReal_ofReal (gaussianKernel_pos (add_pos hv ht) _).le]
  have hCloud : (wrappedPosHeat cloud t x).toReal =
      gaussianKernel m (v+t) x * wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x :=
    actual_wrapped_real_payload_density _ _ hv ht x
  unfold prior
  rw [wrapped_gated_row_smoothed_joint center z x ht A hA cloud base]
  change (ENNReal.ofReal (gaussianKernel r (1+t) (z-center))*
    (f*wrappedPosHeat cloud t x+g*wrappedPosHeat base t x)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (gaussianKernel_pos (by positivity : 0<1+t) _).le,
    ENNReal.toReal_add (ENNReal.mul_ne_top hf (wrappedPosHeat_ne_top cloud ht x))
      (ENNReal.mul_ne_top hg (wrappedPosHeat_ne_top base ht x)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,hCloud,hb]
  change gaussianKernel r (1+t) (z-center)*_ =
    gaussianKernel r (1+t) (z-center)*gaussianKernel m (v+t) x*
      (1+f.toReal*(wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x-1))
  rw [show g.toReal=1-f.toReal by linarith]
  ring

end
end DiffusionLower.Revision20261203
