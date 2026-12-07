import SqrtDiffusion.Diffusion.BrownianDyadicGrid

/-! # The minimum covariance kernel satisfies the exact midpoint recursion -/
namespace SqrtDiffusion.Diffusion.Brownian

private theorem min_even (r s : ℕ) : min (2*r) (2*s) = 2*min r s := by omega

theorem minKernel_even_even (m r s : ℕ) :
    ((min r s : ℕ):ℝ)/(2:ℝ)^m = ((min (2*r) (2*s):ℕ):ℝ)/(2:ℝ)^(m+1) := by
  rw [min_even,pow_succ]
  push_cast
  field_simp

theorem minKernel_even_odd (m r s : ℕ) :
    (((min r s:ℕ):ℝ)/(2:ℝ)^m+((min r (s+1):ℕ):ℝ)/(2:ℝ)^m)/2 =
      ((min (2*r) (2*s+1):ℕ):ℝ)/(2:ℝ)^(m+1) := by
  have he : min r s+min r (s+1) = min (2*r) (2*s+1) := by omega
  rw [← add_div,← Nat.cast_add,he,pow_succ]
  ring

theorem minKernel_odd_odd (m r s : ℕ) :
    (((min r s:ℕ):ℝ)/(2:ℝ)^m+((min r (s+1):ℕ):ℝ)/(2:ℝ)^m+
      ((min (r+1) s:ℕ):ℝ)/(2:ℝ)^m+((min (r+1) (s+1):ℕ):ℝ)/(2:ℝ)^m)/4 +
      (1/(4*(2:ℝ)^m))*(if r=s then 1 else 0) =
      ((min (2*r+1) (2*s+1):ℕ):ℝ)/(2:ℝ)^(m+1) := by
  have he : min r s+min r (s+1)+min (r+1) s+min (r+1) (s+1)+
      (if r=s then 1 else 0) = 2*min (2*r+1) (2*s+1) := by
    split_ifs <;> omega
  have hr : (((min r s+min r (s+1)+min (r+1) s+min (r+1) (s+1)):ℕ):ℝ)+
      (if r=s then 1 else 0) = 2*((min (2*r+1) (2*s+1):ℕ):ℝ) := by
    exact_mod_cast he
  rw [pow_succ]
  push_cast at hr ⊢
  field_simp
  simp only [mul_comm (r:ℝ) 2,mul_comm (s:ℝ) 2]
  linarith

end SqrtDiffusion.Diffusion.Brownian
