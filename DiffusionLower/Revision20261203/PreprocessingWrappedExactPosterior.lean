import DiffusionLower.Revision20261203.PreprocessingWrappedMomentBound

/-! The actual wrapped lattice posterior is exactly a translation of
the same periodic family at the physical Gaussian bridge variance. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4500000
variable {m n : ℕ}

theorem wrapped_periodic_normalizer_positive_finite (U : Fin n → Euc m) (hn : 0<n)
    {ell s : ℝ} (hl : 0<ell) (hs : 0<s) (p : Euc m) :
    empiricalWrappedKernel U ell s p≠0 ∧ empiricalWrappedKernel U ell s p≠∞ := by
  let a := Real.toNNReal s
  have ha : 0<a := Real.toNNReal_pos.2 hs
  have hS : (a:ℝ)=s := Real.coe_toNNReal _ hs.le
  rw [←hS]
  constructor
  · have H := wrapped_true_word_average_lower U hn hl ha p
    intro H0
    rw [show empiricalWrappedReal U ell (a:ℝ) p=
      (empiricalWrappedKernel U ell (a:ℝ) p).toReal from rfl,H0,ENNReal.toReal_zero] at H
    exact (pow_pos (wrappedScalarLower_pos hl ha) _).not_ge H
  · exact empirical_wrapped_ne_top hl ha hn p

theorem actual_wrapped_periodic_payload_posterior (U : Fin n → Euc m)
    (hn : 0<n) {ell v t : ℝ} (hl : 0<ell) (hv : 0<v) (ht : 0<t) (x : Euc m) :
    let P := periodicPayload U ell v
    let p := wrappedBridgeCenter v t x
    let s := wrappedBridgeVariance v t
    Dense.PhysicalChannel.posterior P t x =
      (periodicPayload (fun i => U i-p) ell s).map (fun u => p+u) := by
  intro P p s
  let V := fun i => U i-p
  let Z := empiricalWrappedKernel U ell v 0
  let Z' := empiricalWrappedKernel U ell s p
  let a := ENNReal.ofReal (ell^m/n)
  let c := ENNReal.ofReal (gaussianKernel m (v+t) x)
  let D := ENNReal.ofReal (smoothedDensity P t x)
  let Y := fun k : Fin n × (Fin m → ℤ) => U k.1+latticeShift ell k.2
  let g := fun v x => ENNReal.ofReal (gaussianKernel m v x)
  have hz := wrapped_periodic_normalizer_positive_finite U hn hl hv 0
  let _ : IsProbabilityMeasure P := periodicPayload_probability U ell v hz.1 hz.2
  have hs : 0<s := wrappedBridgeVariance_pos hv ht
  have hz' := wrapped_periodic_normalizer_positive_finite U hn hl hs p
  have hc : c≠0 := (ENNReal.ofReal_pos.2 (gaussianKernel_pos (by positivity) x)).ne'
  have hD : D=c*(Z'/Z) := by
    unfold D
    rw [Dense.PhysicalChannel.ofReal_smoothedDensity P ht]
    exact periodicPayload_convolution U ell hv ht x
  have hDpos := Dense.PhysicalChannel.smoothedDensity_pos P ht x
  have hZ' : empiricalWrappedKernel V ell s 0=Z' := by
    unfold Z' empiricalWrappedKernel
    apply tsum_congr
    intro k
    have S : V k.1+latticeShift ell k.2-0=Y k-p := by unfold V Y; abel
    rw [S]
  have hRatio : Z⁻¹*c/D=(Z')⁻¹ := by
    rw [hD]
    have hc' : c≠∞ := ENNReal.ofReal_ne_top
    have H : Z⁻¹*c*(c*(Z'/Z))⁻¹=(Z')⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hc'),div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hz'.1) (Or.inl hz'.2),inv_inv]
      rw [show Z⁻¹*c*(c⁻¹*((Z')⁻¹*Z))=(Z⁻¹*Z)*(c*c⁻¹)*(Z')⁻¹ by ac_rfl,
        ENNReal.inv_mul_cancel hz.1 hz.2,ENNReal.mul_inv_cancel hc hc',one_mul,one_mul]
    rw [div_eq_mul_inv]
    exact H
  let w := fun y : Euc m => g t (x-y)/D
  have hw : Measurable w := by unfold w g gaussianKernel; fun_prop
  let shift := fun u : Euc m => p+u
  have hShift : Measurable shift := by unfold shift; fun_prop
  have hpost : Dense.PhysicalChannel.posterior P t x=P.withDensity w :=
    (Dense.PhysicalChannel.posterior_eq_withDensity P ht x).trans (congrArg _ (funext fun _ =>
      ENNReal.ofReal_div_of_pos hDpos))
  ext E hE
  rw [hpost,withDensity_apply _ hE,Measure.map_apply hShift hE]
  have hLeft :
      (∫⁻ y in E,w y ∂P)=Z⁻¹*∑' k : Fin n × (Fin m → ℤ), a*g v (Y k)*w (Y k)*E.indicator 1 (Y k) := by
    rw [←lintegral_indicator hE]
    unfold P periodicPayload rawPeriodicPayload
    rw [lintegral_smul_measure,lintegral_sum_measure]
    congr 1
    apply tsum_congr
    intro k
    rw [lintegral_smul_measure,lintegral_dirac' _ (hw.indicator hE)]
    by_cases H : Y k∈E
    · rw [indicator_of_mem H,indicator_of_mem H]
      simp only [Pi.one_apply,mul_one,smul_eq_mul]
      rfl
    · rw [indicator_of_notMem H,indicator_of_notMem H]
      simp only [mul_zero,smul_zero]
  have hRight : periodicPayload V ell s (shift ⁻¹' E)=
      (Z')⁻¹*∑' k : Fin n × (Fin m → ℤ), a*g s (Y k-p)*E.indicator 1 (Y k) := by
    unfold periodicPayload rawPeriodicPayload
    rw [Measure.smul_apply,smul_eq_mul,hZ',Measure.sum_apply _ (hE.preimage hShift)]
    congr 1
    apply tsum_congr
    intro k
    have hY : V k.1+latticeShift ell k.2=Y k-p := by unfold V Y; abel
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (hE.preimage hShift),hY]
    have H : shift (Y k-p)=Y k := by unfold shift; abel
    have hMem : Y k-p∈shift ⁻¹' E ↔ Y k∈E := by
      change shift (Y k-p)∈E ↔ Y k∈E
      rw [H]
    by_cases he : Y k∈E
    · rw [indicator_of_mem he,indicator_of_mem (hMem.2 he)]
      rfl
    · rw [indicator_of_notMem he,indicator_of_notMem (fun h => he (hMem.1 h))]
  rw [hLeft,hRight,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have H : g v (Y k)*g t (x-Y k)=c*g s (Y k-p) := by
    unfold g c
    rw [←ENNReal.ofReal_mul (gaussianKernel_pos hv _).le,wrapped_gaussian_kernel_product hv ht,
      ENNReal.ofReal_mul (gaussianKernel_pos (by positivity) x).le]
  unfold w
  rw [div_eq_mul_inv]
  calc
    _ = Z⁻¹ * (a*(g v (Y k)*g t (x-Y k))*D⁻¹*E.indicator 1 (Y k)) := by ac_rfl
    _ = (Z⁻¹*c/D)*(a*g s (Y k-p)*E.indicator 1 (Y k)) := by rw [H,div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [hRatio]

end
end DiffusionLower.Revision20261203
