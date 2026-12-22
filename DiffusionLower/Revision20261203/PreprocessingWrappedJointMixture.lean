import DiffusionLower.Revision20261203.PreprocessingWrappedJointLaw

/-! Actual uniform-label Gaussian-gated ambient prior and its exact
positive-time density ratio relative to the public all-Gaussian
payload law. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

def wrappedGatedAmbientPrior (c : I → Euc r) (A : I → Euc r → ℝ)
    (cloud : I → Measure (Euc m)) (base : Measure (Euc m)) : Measure (Euc (r+m)) :=
  ∑ i : I, (Fintype.card I:ℝ≥0∞)⁻¹ •
    (wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map (physicalBlockSplit r m).symm

theorem wrappedGatedAmbientPrior_probability (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (cloud : I → Measure (Euc m)) (hc : ∀ i, IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    IsProbabilityMeasure (wrappedGatedAmbientPrior c A cloud base) := by
  let e := physicalBlockSplit r m
  let R := fun i : I => (wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map e.symm
  have hP (i : I) : IsProbabilityMeasure (R i) := by
    let _ : IsProbabilityMeasure (cloud i) := hc i
    exact (Measure.isProbabilityMeasure_map_iff e.symm.continuous.measurable.aemeasurable).2
      (wrappedGatedLabelPayload_probability (c i) (A i) (hA i) (hB i) (cloud i) base)
  constructor
  change (∑ i : I, (Fintype.card I:ℝ≥0∞)⁻¹ • R i) Set.univ=1
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,fun i => (hP i).measure_univ,
    mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel
    (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne') (ENNReal.natCast_ne_top _)

def wrappedPublicLabelPosterior (c : I → Euc r) (z : Euc r) (t : ℝ) (i : I) : ℝ :=
  gaussianKernel r (1+t) (z-c i) / ∑ j : I, gaussianKernel r (1+t) (z-c j)

omit [Nonempty I] in
theorem wrappedPublicLabelPosterior_nonnegative (c : I → Euc r) (z : Euc r)
    {t : ℝ} (ht : 0 < t) (i : I) : 0 ≤ wrappedPublicLabelPosterior c z t i := by
  unfold wrappedPublicLabelPosterior
  exact div_nonneg (gaussianKernel_pos (by positivity : 0<1+t) _).le
    (Finset.sum_nonneg (fun j _ => (gaussianKernel_pos (by positivity : 0<1+t) _).le))

theorem wrappedPublicLabelPosterior_sum (c : I → Euc r) (z : Euc r) {t : ℝ} (ht : 0 < t) :
    ∑ i, wrappedPublicLabelPosterior c z t i=1 := by
  unfold wrappedPublicLabelPosterior
  rw [← Finset.sum_div,div_self]
  exact (Finset.sum_pos (fun i _ => gaussianKernel_pos (by positivity : 0<1+t) _)
    Finset.univ_nonempty).ne'

theorem wrapped_cloud_probability {n : ℕ} {ell v : ℝ}
    (hL : 0 < ell) (hv : 0 < v) (hn : 0 < n) (U : Fin n → Fin m → ℝ) :
    IsProbabilityMeasure (periodicPayload (wrappedPhaseCloud U) ell v) := by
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
  exact periodicPayload_probability _ _ _ hNZ hN

theorem wrapped_gated_ambient_smoothed_density (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (z : Euc r) (x : Euc m) :
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    (wrappedPosHeat prior t ((physicalBlockSplit r m).symm (z,x))).toReal =
      (Fintype.card I:ℝ)⁻¹ * (gaussianKernel m (v+t) x *
        ∑ i, gaussianKernel r (1+t) (z-c i)*
          (1+trueWrappedBridgeGate (c i) z t (A i)*
            (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1))) := by
  intro cloud base prior
  let e := physicalBlockSplit r m
  let w : ℝ≥0∞ := (Fintype.card I:ℝ≥0∞)⁻¹
  let R := fun i => (wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map e.symm
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  have hP (i : I) : IsProbabilityMeasure (R i) := by
    let _ : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hL hv (hn i) (U i)
    exact (Measure.isProbabilityMeasure_map_iff e.symm.continuous.measurable.aemeasurable).2
      (wrappedGatedLabelPayload_probability (c i) (A i) (hA i) (hB i) (cloud i) base)
  have hw : w≠∞ := ENNReal.inv_ne_top.2
    (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne')
  have hHeat (i : I) : wrappedPosHeat (R i) t (e.symm (z,x))≠∞ := by
    let _ := hP i
    exact wrappedPosHeat_ne_top (R i) ht _
  change (wrappedPosHeat (∑ i : I, w • R i) t (e.symm (z,x))).toReal=_
  unfold wrappedPosHeat
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure]
  change (∑ i, w*wrappedPosHeat (R i) t (e.symm (z,x))).toReal=_
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hw (hHeat i))]
  simp_rw [ENNReal.toReal_mul,← Finset.mul_sum,show w.toReal=(Fintype.card I:ℝ)⁻¹ by
    unfold w; rw [ENNReal.toReal_inv,ENNReal.toReal_natCast]]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (wrappedPosHeat ((wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map e.symm)
      t (e.symm (z,x))).toReal=_
  rw [wrapped_gated_periodic_row_smoothed_ratio (c i) z x hL hv ht (U i) (hn i) (A i) (hA i) (hB i)]
  ring

theorem wrapped_span_joint_ratio_floor (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (n : I → ℕ) (_hn : ∀ i, 0 < n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v t : ℝ} (_hL : 0 < ell) (_hv : 0 < v) (ht : 0 < t) (z : Euc r) (x : Euc m) :
    1/2 ≤ 1+∑ i, wrappedPublicLabelPosterior c z t i * trueWrappedBridgeGate (c i) z t (A i) *
      (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1) := by
  have hTerm (i : I) : 0 ≤ wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x := by
    unfold wrappedPayloadRatioReal empiricalWrappedReal
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hG (i : I) : trueWrappedBridgeGate (c i) z t (A i) ≤ 1/2 := by
    have H := (wrapped_label_bridge_gate_masses (c i) z ht (A i) (hA i) (hB i)).1
    have H' := ENNReal.toReal_mono (by norm_num : (1/2:ℝ≥0∞)≠∞) H
    simpa [trueWrappedBridgeGate,ENNReal.toReal_div] using H'
  have hS : -1/2 ≤ ∑ i, wrappedPublicLabelPosterior c z t i * trueWrappedBridgeGate (c i) z t (A i) *
      (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1) := by
    calc
      _ = ∑ i : I, wrappedPublicLabelPosterior c z t i * (-1/2) := by
        rw [← Finset.sum_mul,wrappedPublicLabelPosterior_sum c z ht,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (wrappedPublicLabelPosterior_nonnegative c z ht i)
        have hNon : 0 ≤ trueWrappedBridgeGate (c i) z t (A i) := ENNReal.toReal_nonneg
        nlinarith [mul_nonneg hNon (hTerm i),hG i]
  linarith

theorem wrapped_gated_ambient_native_ratio (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y ∈ Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0 < n i) (U : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (z : Euc r) (x : Euc m) :
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c A cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    let q := (physicalBlockSplit r m).symm (z,x)
    (wrappedPosHeat prior t q).toReal/(wrappedPosHeat pubRef t q).toReal =
      1+∑ i, wrappedPublicLabelPosterior c z t i * trueWrappedBridgeGate (c i) z t (A i) *
        (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1) := by
  intro cloud base prior pubRef q
  have hNative := wrapped_gated_ambient_smoothed_density c A hA hB n hn U hL hv ht z x
  have hPublic := wrapped_gated_ambient_smoothed_density c (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) n hn U hL hv ht z x
  have hD : (wrappedPosHeat prior t q).toReal =
      (Fintype.card I:ℝ)⁻¹ *
        (gaussianKernel m (v+t) x *
          ∑ i, gaussianKernel r (1+t) (z-c i)*
            (1+trueWrappedBridgeGate (c i) z t (A i)*
              (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1))) := hNative
  have hP : (wrappedPosHeat pubRef t q).toReal =
      (Fintype.card I:ℝ)⁻¹ *
        (gaussianKernel m (v+t) x*∑ i, gaussianKernel r (1+t) (z-c i)) := by
    dsimp only at hPublic
    simpa [trueWrappedBridgeGate,pubRef,q,cloud,base] using hPublic
  let X := (Fintype.card I:ℝ)⁻¹*gaussianKernel m (v+t) x
  let Y := ∑ i : I, gaussianKernel r (1+t) (z-c i)
  let G (i : I) := trueWrappedBridgeGate (c i) z t (A i)*
    (wrappedPayloadRatioReal (wrappedPhaseCloud (U i)) ell v t x-1)
  have hX : 0 < X := mul_pos (inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.mpr ‹Nonempty I›)))
    (gaussianKernel_pos (add_pos hv ht) _)
  have hY : 0 < Y := Finset.sum_pos (fun i _ => gaussianKernel_pos (by positivity : 0<1+t) _)
    Finset.univ_nonempty
  rw [hD,hP,← mul_assoc,← mul_assoc]
  change X*(∑ i, gaussianKernel r (1+t) (z-c i)*(1+G i))/(X*Y) = _
  rw [mul_div_mul_left _ _ hX.ne']
  have heq : (∑ i, gaussianKernel r (1+t) (z-c i)*(1+G i)) =
      Y+∑ i, gaussianKernel r (1+t) (z-c i)*G i := by
    simp_rw [mul_add,mul_one,Finset.sum_add_distrib,Y]
  rw [heq,add_div,div_self hY.ne',Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold G wrappedPublicLabelPosterior Y
  ring

end
end DiffusionLower.Revision20261203
