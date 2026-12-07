import SqrtDiffusion.Algorithm.DigestionScoreProgram
import SqrtDiffusion.Simulation.PhysicalTimeClipping

/-! Exact normalized smallness of the literal single E.2 corrector. -/
noncomputable section
open SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion

theorem ProgramConfig.radius_ratio (c : ProgramConfig) {h : ℝ}
    (hh : 0 < h) (hη : 0 < c.eta) (hσ : 0 ≤ c.sigma) :
    (c.localRadius h)^2*h/c.eta = 4*c.Cclip^2*c.sigma := by
  unfold ProgramConfig.localRadius
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hh,ne_of_gt hη]

theorem ProgramConfig.order_le (c : ProgramConfig) (hell : 1 ≤ c.ell) :
    (c.order : ℝ)+1 ≤ 4*c.ell := by
  change (⌈2*c.ell⌉₊ : ℝ)+1 ≤ 4*c.ell
  have h := Nat.ceil_lt_add_one (by linarith only [hell] : 0 ≤ 2*c.ell)
  linarith

theorem ProgramConfig.order_moment_ge_two (c : ProgramConfig) (hell : 1 ≤ c.ell) :
    2 ≤ (c.order : ℝ)+1 := by
  have h : 2*c.ell ≤ (c.order : ℝ) := Nat.le_ceil _
  linarith

/-- The digest product smallness is stronger than both exact single-interval
native endpoint-density premises. The reserve is uniform in the step size. -/
theorem ProgramConfig.corrector_budget (c : ProgramConfig) {h : ℝ}
    (hh : 0 < h) (hη : 0 < c.eta) (hσ : 0 ≤ c.sigma) (hell : 1 ≤ c.ell)
    (hclip : 0 ≤ c.Cclip) (htiny : 16*c.Cclip^2*c.sigma*c.ell ≤ 1/128) :
    let R := c.localRadius h
    let p := (c.order : ℝ)+1
    R^2*h/c.eta*p ≤ 1/128 ∧ 2*R^2*h/c.eta ≤ 1/128 ∧
      momentFactor c.eta h R p ≤ 1/5 := by
  dsimp only
  have hr : c.localRadius h ^ 2*h/c.eta*((c.order:ℝ)+1) ≤ 1/128 := by
    rw [c.radius_ratio hh hη hσ]
    calc
      _ ≤ (4*c.Cclip^2*c.sigma)*(4*c.ell) :=
        mul_le_mul_of_nonneg_left (c.order_le hell) (by positivity)
      _ = 16*c.Cclip^2*c.sigma*c.ell := by ring
      _ ≤ _ := htiny
  have hR : 0 ≤ c.localRadius h := mul_nonneg hclip (Real.sqrt_nonneg _)
  have hp := c.order_moment_ge_two hell
  have hq : 0 ≤ (c.localRadius h)^2*h/c.eta := by positivity
  have htwo := (mul_le_mul_of_nonneg_left hp hq).trans hr
  have hsmall := momentFactor_le_fifth_of_budget hη hh.le hR hp
    (hr.trans (by norm_num))
  refine ⟨hr,?_,hsmall⟩
  convert htwo using 1; ring

end SqrtDiffusion.Algorithm.Digestion
