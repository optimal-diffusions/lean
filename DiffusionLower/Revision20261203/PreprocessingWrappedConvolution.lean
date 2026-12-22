import DiffusionLower.Revision20261203.PreprocessingWrappedGaussian
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Integrating the exact Gaussian bridge over the original countable
collection of periodic copies. The unnormalized identity is meaningful
without any unjustified interchange of signed series. -/

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m n : ℕ}
local notation "Grid" => (Fin m → ℤ)

def latticeShift (ℓ : ℝ) (h : Grid) : Euc m :=
  ℓ • WithLp.toLp 2 (fun i => (h i:ℝ))

def empiricalWrappedKernel (U : Fin n → Euc m) (ℓ s : ℝ) (p : Euc m) : ℝ≥0∞ :=
  ∑' k : Fin n × Grid, ENNReal.ofReal (ℓ^m/n) *
    ENNReal.ofReal (gaussianKernel m s (U k.1 + latticeShift ℓ k.2-p))

def rawPeriodicPayload (U : Fin n → Euc m) (ℓ v : ℝ) : Measure (Euc m) :=
  Measure.sum (fun k : Fin n × Grid =>
    (ENNReal.ofReal (ℓ^m/n) * ENNReal.ofReal
      (gaussianKernel m v (U k.1+latticeShift ℓ k.2))) •
    Measure.dirac (U k.1+latticeShift ℓ k.2))

theorem rawPeriodicPayload_mass (U : Fin n → Euc m) (ℓ v : ℝ) :
    rawPeriodicPayload U ℓ v Set.univ=empiricalWrappedKernel U ℓ v 0 := by
  simp [rawPeriodicPayload,empiricalWrappedKernel,Measure.sum_apply _ MeasurableSet.univ]

def periodicPayload (U : Fin n → Euc m) (ℓ v : ℝ) : Measure (Euc m) :=
  (empiricalWrappedKernel U ℓ v 0)⁻¹ • rawPeriodicPayload U ℓ v

theorem periodicPayload_probability (U : Fin n → Euc m) (ℓ v : ℝ)
    (h0 : empiricalWrappedKernel U ℓ v 0 ≠ 0) (h1 : empiricalWrappedKernel U ℓ v 0 ≠ ∞) :
    IsProbabilityMeasure (periodicPayload U ℓ v) := by
  constructor
  rw [periodicPayload,Measure.smul_apply,smul_eq_mul,rawPeriodicPayload_mass,ENNReal.inv_mul_cancel h0 h1]

private theorem gaussianKernel_nonnegative {v : ℝ} (hv : 0 ≤ v) (x : Euc m) :
    0 ≤ gaussianKernel m v x := by
  unfold gaussianKernel
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

private theorem gaussianKernel_neg (v : ℝ) (x : Euc m) :
    gaussianKernel m v (-x)=gaussianKernel m v x := by simp [gaussianKernel]

theorem rawPeriodicPayload_convolution (U : Fin n → Euc m) (ℓ : ℝ)
    {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : Euc m) :
    (∫⁻ y, ENNReal.ofReal (gaussianKernel m t (x-y)) ∂rawPeriodicPayload U ℓ v) =
      ENNReal.ofReal (gaussianKernel m (v+t) x) *
        empiricalWrappedKernel U ℓ (wrappedBridgeVariance v t) (wrappedBridgeCenter v t x) := by
  let f := fun y : Euc m => ENNReal.ofReal (gaussianKernel m t (x-y))
  have hf : Measurable f := by unfold f gaussianKernel; fun_prop
  unfold rawPeriodicPayload
  rw [lintegral_sum_measure]
  unfold empiricalWrappedKernel
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  let y := U k.1+latticeShift ℓ k.2
  let c := ENNReal.ofReal (ℓ^m/n)
  change (∫⁻ z, f z ∂((c * ENNReal.ofReal (gaussianKernel m v y)) • Measure.dirac y)) =
    ENNReal.ofReal (gaussianKernel m (v+t) x)*
      (c*ENNReal.ofReal (gaussianKernel m (wrappedBridgeVariance v t) (y-wrappedBridgeCenter v t x)))
  rw [lintegral_smul_measure,lintegral_dirac' _ hf]
  change (c * ENNReal.ofReal (gaussianKernel m v y))*ENNReal.ofReal (gaussianKernel m t (x-y)) = _
  rw [mul_assoc,← ENNReal.ofReal_mul (gaussianKernel_nonnegative hv.le y),
    wrapped_gaussian_kernel_product hv ht,
    ENNReal.ofReal_mul (gaussianKernel_nonnegative (by positivity) x)]
  ac_rfl

theorem periodicPayload_convolution (U : Fin n → Euc m) (ℓ : ℝ)
    {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : Euc m) :
    (∫⁻ y, ENNReal.ofReal (gaussianKernel m t (x-y)) ∂periodicPayload U ℓ v) =
      ENNReal.ofReal (gaussianKernel m (v+t) x) *
        (empiricalWrappedKernel U ℓ (wrappedBridgeVariance v t) (wrappedBridgeCenter v t x) /
          empiricalWrappedKernel U ℓ v 0) := by
  rw [periodicPayload,lintegral_smul_measure,rawPeriodicPayload_convolution U ℓ hv ht,div_eq_mul_inv]
  simp only [smul_eq_mul]
  ac_rfl

end
end DiffusionLower.Revision20261203
