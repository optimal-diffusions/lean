import DiffusionLower.Model.Basic

/-! The exact completing-the-square identity for the wrapped payload
construction in (A.17). It keeps the true arbitrary variance parameter,
so later sums over lattice shifts preserve the native convolution. -/

open Real InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}

def wrappedBridgeVariance (v t : ℝ) : ℝ := v*t/(v+t)

def wrappedBridgeCenter (v t : ℝ) (x : Euc m) : Euc m := (v/(v+t)) • x

theorem wrappedBridgeVariance_pos {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    0 < wrappedBridgeVariance v t := by unfold wrappedBridgeVariance; positivity

theorem wrapped_gaussian_square {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (x y : Euc m) :
    -‖y‖^2/(2*v) + -‖x-y‖^2/(2*t) =
    -‖x‖^2/(2*(v+t)) + -‖y-wrappedBridgeCenter v t x‖^2/(2*wrappedBridgeVariance v t) := by
  have h : 0 ≤ v/(v+t) := by positivity
  have hSum : 0 < v+t := by positivity
  unfold wrappedBridgeVariance wrappedBridgeCenter
  simp only [norm_sub_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,abs_of_nonneg h,
    real_inner_comm y x]
  field_simp [hv.ne',ht.ne',hSum.ne']
  ring

theorem wrapped_gaussian_kernel_product {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (x y : Euc m) :
    gaussianKernel m v y*gaussianKernel m t (x-y) =
      gaussianKernel m (v+t) x*gaussianKernel m (wrappedBridgeVariance v t) (y-wrappedBridgeCenter v t x) := by
  have hB : 0 < wrappedBridgeVariance v t := wrappedBridgeVariance_pos hv ht
  have hSum : 0 < v+t := by positivity
  have hV : 0 ≤ 2*Real.pi*v := by positivity
  have hT : 0 ≤ 2*Real.pi*t := by positivity
  have hVT : 0 ≤ 2*Real.pi*(v+t) := by positivity
  have hW : 0 ≤ 2*Real.pi*wrappedBridgeVariance v t := by positivity
  have hNorm : 2*Real.pi*v*(2*Real.pi*t)=2*Real.pi*(v+t)*(2*Real.pi*wrappedBridgeVariance v t) := by
    unfold wrappedBridgeVariance
    field_simp
  unfold gaussianKernel
  rw [mul_mul_mul_comm,mul_mul_mul_comm (a:=(2*Real.pi*(v+t))^(-(m:ℝ)/2)),
    ← mul_rpow hV hT,← mul_rpow hVT hW,hNorm,← exp_add,← exp_add,wrapped_gaussian_square hv ht]

end
end DiffusionLower.Revision20261203
