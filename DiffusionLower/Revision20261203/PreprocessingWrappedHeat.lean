import DiffusionLower.Revision20261203.PreprocessingWrappedConvolution
import DiffusionLower.Revision20261203.PreprocessingGaussianSemigroup

/-! The actual empirical wrapped Gaussian is a positive heat flow.
A uniform density envelope at the minimal retained variance propagates
to all later variances, including the true normalizer at zero. This
avoids a separate time mesh in (A.19). -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {m n : ℕ}

theorem empiricalWrappedKernel_measurable (U : Fin n → Euc m) (ℓ T : ℝ) :
    Measurable (empiricalWrappedKernel U ℓ T) := by
  unfold empiricalWrappedKernel
  exact Measurable.tsum (fun k => by unfold gaussianKernel; fun_prop)

theorem actual_empirical_wrapped_heat (U : Fin n → Euc m) (ℓ : ℝ)
    {T s : ℝ} (hT : 0<T) (hs : 0<s) (x : Euc m) :
    (∫⁻ y, empiricalWrappedKernel U ℓ T y * ENNReal.ofReal (gaussianKernel m s (x-y))
      ∂(volume : Measure (Euc m)))=empiricalWrappedKernel U ℓ (T+s) x := by
  let k := fun y => ENNReal.ofReal (gaussianKernel m s (x-y))
  let p := fun i : Fin n × (Fin m → ℤ) => U i.1+latticeShift ℓ i.2
  let c : ℝ≥0∞ := ENNReal.ofReal (ℓ^m/n)
  let f := fun i y => c*ENNReal.ofReal (gaussianKernel m T (y-p i))
  have hf (i : Fin n × (Fin m → ℤ)) : Measurable (f i) := by unfold f gaussianKernel; fun_prop
  have hk : Measurable k := by unfold k gaussianKernel; fun_prop
  have h1 (y : Euc m) : empiricalWrappedKernel U ℓ T y=∑' i, f i y := by
    unfold empiricalWrappedKernel f
    apply tsum_congr
    intro i
    congr 2
    change gaussianKernel m T (p i-y)=gaussianKernel m T (y-p i)
    unfold gaussianKernel
    rw [norm_sub_rev]
  have hSplit (y : Euc m) :
      empiricalWrappedKernel U ℓ T y * ENNReal.ofReal (gaussianKernel m s (x-y))=∑' i, f i y*k y := by
    rw [h1,ENNReal.tsum_mul_right]
  simp_rw [hSplit]
  have hProd (i : Fin n × (Fin m → ℤ)) :
      AEMeasurable (fun y => f i y*k y) (volume : Measure (Euc m)) := ((hf i).mul hk).aemeasurable
  rw [lintegral_tsum hProd]
  unfold empiricalWrappedKernel
  apply tsum_congr
  intro i
  have hShift (y : Euc m) : f i y*k y = c * (ENNReal.ofReal (gaussianKernel m T (y-p i)) * k y) := by
    unfold f
    rw [mul_assoc]
  simp_rw [hShift]
  rw [lintegral_const_mul _ (by unfold k gaussianKernel; fun_prop),bridge_kernel_lintegral hT hs]
  congr 2
  change gaussianKernel m (T+s) (x-p i)=gaussianKernel m (T+s) (p i-x)
  unfold gaussianKernel
  rw [norm_sub_rev]

theorem empirical_wrapped_uniform_envelope_propagates
    (U : Fin n → Euc m) (ℓ : ℝ) {T s : ℝ} (hT : 0<T) (hs : 0<s)
    {a b : ℝ≥0∞} (h : ∀ x, a≤empiricalWrappedKernel U ℓ T x ∧ empiricalWrappedKernel U ℓ T x≤b)
    (x : Euc m) :
    a≤empiricalWrappedKernel U ℓ (T+s) x ∧ empiricalWrappedKernel U ℓ (T+s) x≤b := by
  let k := fun y => ENNReal.ofReal (gaussianKernel m s (x-y))
  have hk : Measurable k := by unfold k gaussianKernel; fun_prop
  have hOne : (∫⁻ y, k y ∂(volume : Measure (Euc m)))=1 := by
    have hg (y : Euc m) : gaussianKernel m s (x-y)=gaussianKernel m s (y-x) := by
      unfold gaussianKernel
      rw [norm_sub_rev]
    unfold k
    simp_rw [hg]
    exact lintegral_gaussian_kernel_eq_one hs x
  rw [← actual_empirical_wrapped_heat U ℓ hT hs]
  constructor
  · have H := lintegral_mono (μ:=(volume : Measure (Euc m))) (fun y => mul_le_mul' (h y).1 (le_rfl : k y≤k y))
    change (∫⁻ y, a*k y)≤∫⁻ y, empiricalWrappedKernel U ℓ T y*k y at H
    rw [lintegral_const_mul _ hk,hOne,mul_one] at H
    exact H
  · have H := lintegral_mono (μ:=(volume : Measure (Euc m))) (fun y => mul_le_mul' (h y).2 (le_rfl : k y≤k y))
    change (∫⁻ y, empiricalWrappedKernel U ℓ T y*k y)≤∫⁻ y, b*k y at H
    rw [lintegral_const_mul _ hk,hOne,mul_one] at H
    exact H

end
end DiffusionLower.Revision20261203
