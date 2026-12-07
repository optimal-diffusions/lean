import SqrtDiffusion.Diffusion.BrownianCovarianceStep
import SqrtDiffusion.Diffusion.BrownianMinRecursion

/-! # All cross-covariances of the genuine dyadic Gaussian vector -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory

theorem amplitude_sq_grid (m : ℕ) : amplitude m ^ 2 = 1/(4*(2:ℝ)^m) := by
  rw [amplitude_sq,div_pow,one_pow]
  ring

theorem dyadicCov_eq_min (m : ℕ) {r s : ℕ} (hr : r ≤ 2^m) (hs : s ≤ 2^m) :
    dyadicCov m r s = ((min r s:ℕ):ℝ)/(2:ℝ)^m := by
  induction m generalizing r s with
  | zero =>
    have hr' : r ≤ 1 := by simpa using hr
    have hs' : s ≤ 1 := by simpa using hs
    interval_cases r <;> interval_cases s <;> norm_num [dyadicCov_zero]
  | succ m ih =>
    have parity (n : ℕ) : ∃ q, n=2*q ∨ n=2*q+1 := by
      exact ⟨n/2,by omega⟩
    obtain ⟨r,rfl|rfl⟩ := parity r
    · obtain ⟨s,rfl|rfl⟩ := parity s
      · have hrb : r ≤ 2^m := by rw [pow_succ] at hr; omega
        have hsb : s ≤ 2^m := by rw [pow_succ] at hs; omega
        rw [dyadicCov_even_even,ih hrb hsb]
        exact minKernel_even_even m r s
      · have hrb : r ≤ 2^m := by rw [pow_succ] at hr; omega
        have hsb : s < 2^m := by rw [pow_succ] at hs; omega
        rw [dyadicCov_even_odd m r hsb,ih hrb hsb.le,ih hrb (by omega)]
        exact minKernel_even_odd m r s
    · obtain ⟨s,rfl|rfl⟩ := parity s
      · have hrb : r < 2^m := by rw [pow_succ] at hr; omega
        have hsb : s ≤ 2^m := by rw [pow_succ] at hs; omega
        rw [dyadicCov_comm,dyadicCov_even_odd m s hrb,ih hsb hrb.le,ih hsb (by omega),
          min_comm (2*r+1) (2*s)]
        exact minKernel_even_odd m s r
      · have hrb : r < 2^m := by rw [pow_succ] at hr; omega
        have hsb : s < 2^m := by rw [pow_succ] at hs; omega
        rw [dyadicCov_odd_odd m hrb hsb,ih hrb.le hsb.le,
          ih hrb.le (by omega),ih (by omega) hsb.le,ih (by omega) (by omega),amplitude_sq_grid]
        exact minKernel_odd_odd m r s

theorem dyadicCov_eq_min_time (m : ℕ) (r s : Fin (2^m+1)) :
    dyadicCov m r.val s.val = min (gridPoint m r.val) (gridPoint m s.val) := by
  rw [dyadicCov_eq_min m (by omega) (by omega)]
  simp only [gridPoint,Nat.cast_min,min_div_div_right (by positivity : 0 ≤ (2:ℝ)^m)]

end SqrtDiffusion.Diffusion.Brownian
