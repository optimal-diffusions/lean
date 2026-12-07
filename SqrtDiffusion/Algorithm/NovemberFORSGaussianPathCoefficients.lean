import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSProgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The exact scalar Gram identities and derivatives of the interpolant
used in the physical CCDR factor instruction (Appendix F, Lemma F.1).
The factor of one half records the variances of the anchor and noise. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

theorem pathPoint_gram (r : ℝ) : a r ^ 2 + (1-a r)^2/2 + b r ^ 2/2 = 1 := by
  let t := (2*Real.pi/3)*(1-r)
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  change ((1+2*Real.cos t)/3)^2 + (1-(1+2*Real.cos t)/3)^2/2 +
    (2/Real.sqrt 3*Real.sin t)^2/2 = 1
  field_simp
  rw [hs]
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem pathPointVelocity_gram (r : ℝ) :
    a r * adot r - (1-a r)*adot r/2 + b r * bdot r/2 = 0 := by
  let t := (2*Real.pi/3)*(1-r)
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  change ((1+2*Real.cos t)/3)*((4*Real.pi/9)*Real.sin t) -
    (1-(1+2*Real.cos t)/3)*((4*Real.pi/9)*Real.sin t)/2 +
    (2/Real.sqrt 3*Real.sin t)*(-(4*Real.pi/(3*Real.sqrt 3))*Real.cos t)/2 = 0
  field_simp
  rw [hs]
  ring

theorem pathVelocity_gram (r : ℝ) :
    (3/2:ℝ)*adot r ^ 2 + bdot r ^ 2/2 = 8*Real.pi^2/27 := by
  let t := (2*Real.pi/3)*(1-r)
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  change 3/2*((4*Real.pi/9)*Real.sin t)^2+
    (-(4*Real.pi/(3*Real.sqrt 3))*Real.cos t)^2/2 = 8*Real.pi^2/27
  field_simp
  rw [hs]
  linear_combination 34992 * (Real.sin_sq_add_cos_sq t)

theorem hasDerivAt_a (r : ℝ) : HasDerivAt a (adot r) r := by
  have h := (((((hasDerivAt_id r).const_sub 1).const_mul (2*Real.pi/3)).cos.const_mul 2).const_add 1).div_const 3
  convert h using 1
  · rfl
  · dsimp [adot]; ring

theorem hasDerivAt_b (r : ℝ) : HasDerivAt b (bdot r) r := by
  have h := (((hasDerivAt_id r).const_sub 1).const_mul (2*Real.pi/3)).sin.const_mul (2/Real.sqrt 3)
  convert h using 1
  · rfl
  · dsimp [bdot]; ring

theorem path_coefficients_zero : a 0 = 0 ∧ b 0 = 1 := by
  have ht : 2*Real.pi/3*(1-(0:ℝ)) = Real.pi-Real.pi/3 := by ring
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  rw [a,b,ht, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor
  · norm_num
  · field_simp

theorem path_coefficients_one : a 1 = 1 ∧ b 1 = 0 := by
  norm_num [a,b]

/-- The interpolated velocity is the actual derivative of the path in the program. -/
theorem hasDerivAt_factorPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x anchor z : E) (r : ℝ) :
    HasDerivAt (fun t => a t • x + (1-a t) • anchor + b t • z)
      (adot r • (x-anchor) + bdot r • z) r := by
  have h := (((hasDerivAt_a r).smul_const x).add
    (((hasDerivAt_a r).const_sub 1).smul_const anchor)).add ((hasDerivAt_b r).smul_const z)
  simpa [Pi.add_def, smul_sub, sub_eq_add_neg, add_assoc] using h

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
