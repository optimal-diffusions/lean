import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The two signed likelihood exponents control complex L² deviation on
the full complex plane; no separate branch restriction on the phase. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

private theorem exp_double (x : ℝ) : Real.exp (2*x) = (Real.exp x)^2 := by
  rw [two_mul, Real.exp_add, pow_two]

private theorem signed_exp_range (y : ℝ) :
    4*y^2 ≤ Real.exp (4*y)+Real.exp (-4*y)-2 := by
  have he : Real.exp (4*y)+Real.exp (-4*y)-2 =
      (Real.exp (2*y)-Real.exp (-(2*y)))^2 := by
    rw [sub_sq]
    have hpos : Real.exp (4*y) = (Real.exp (2*y))^2 := by
      rw [← exp_double]; congr 1; ring
    have hneg : Real.exp (-4*y) = (Real.exp (-(2*y)))^2 := by
      rw [← exp_double]; congr 1; ring
    have hp : Real.exp (2*y)*Real.exp (-(2*y)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [hpos,hneg]
    nlinarith only [hp]
  rw [he]
  have h (t : ℝ) (ht : 0 ≤ t) :
      2*t ≤ Real.exp (2*t)-Real.exp (-(2*t)) := by
    linarith [Real.add_one_le_exp (2*t), Real.exp_le_one_iff.mpr (by linarith : -(2*t) ≤ 0)]
  by_cases hy : 0 ≤ y
  · nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*y) (h y hy) 2]
  · have H := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(-y)) (h (-y) (by linarith)) 2
    rw [mul_neg,neg_neg] at H
    nlinarith only [H]

private theorem abs_phase_le (y : ℝ) : ‖Complex.exp (Complex.I * (y:ℂ))-1‖ ≤ 2*|y| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change 2*|Real.sin (y/2)| ≤ 2*|y|
  have h := Real.abs_sin_le_abs (x := y/2)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith [abs_nonneg y]

private theorem complex_exp_difference_le (x y : ℝ) :
    ‖Complex.exp ((x:ℂ)+Complex.I*(y:ℂ))-1‖ ≤
      |Real.exp x-1|+2*Real.exp x*|y| := by
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  have he : (Real.exp x:ℂ)*Complex.exp (Complex.I*(y:ℂ))-1 =
      ((Real.exp x:ℂ)-1)+(Real.exp x:ℂ)*(Complex.exp (Complex.I*(y:ℂ))-1) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg x)]
  apply add_le_add_right
  have h := mul_le_mul_of_nonneg_left (abs_phase_le y) (Real.exp_nonneg x)
  exact h.trans_eq (by ring)

private theorem real_exp_rem_ge (x : ℝ) :
    2*(Real.exp x-1)^2 ≤ Real.exp (4*x)-1-4*x := by
  have h₂ := Real.add_one_le_exp (2*x)
  have h₁ := Real.add_one_le_exp x
  have he₂ : Real.exp (4*x) = (Real.exp (2*x))^2 := by
    rw [← exp_double]; congr 1; ring
  calc
    _ ≤ 2*(Real.exp (2*x)-1-2*x) := by rw [exp_double]; nlinarith only [h₁]
    _ ≤ _ := by rw [he₂]; nlinarith [sq_nonneg (Real.exp (2*x)-1)]

set_option maxHeartbeats 1000000 in
theorem complex_exp_sub_one_sq_le_signed (z : ℂ) :
    ‖Complex.exp z-1‖^2 ≤ (2+2*Real.exp 2)*
      ((Real.exp (4*(z.re+z.im))-1-4*(z.re+z.im))+
       (Real.exp (4*(z.re-z.im))-1-4*(z.re-z.im))) := by
  let x := z.re
  let y := z.im
  let S := (Real.exp (4*(x+y))-1-4*(x+y))+(Real.exp (4*(x-y))-1-4*(x-y))
  let P := Real.exp (4*x)-1-4*x
  have hS : S = 2*P+Real.exp (4*x)*(Real.exp (4*y)+Real.exp (-4*y)-2) := by
    unfold S P
    rw [show 4*(x+y)=4*x+4*y by ring,show 4*(x-y)=4*x+(-4*y) by ring,Real.exp_add,Real.exp_add]
    ring
  have hP : 0 ≤ P := by dsimp [P]; linarith [Real.add_one_le_exp (4*x)]
  have hRange := mul_le_mul_of_nonneg_left (signed_exp_range y) (Real.exp_nonneg (4*x))
  have hSnon : 0 ≤ S := by nlinarith only [hS,hP,hRange, mul_nonneg (Real.exp_nonneg (4*x)) (show 0 ≤ 4*y^2 by positivity)]
  change ‖Complex.exp z-1‖^2 ≤ (2+2*Real.exp 2)*S
  by_cases hx : -1 ≤ x
  · have hZ : (x:ℂ)+Complex.I*(y:ℂ)=z := by
      rw [mul_comm]
      exact Complex.re_add_im z
    have hTri := complex_exp_difference_le x y
    rw [hZ] at hTri
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hAB (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
    have hpow : (2*Real.exp x*|y|)^2 = 4*Real.exp (2*x)*y^2 := by
      rw [exp_double,mul_pow,mul_pow,sq_abs]
      ring
    have hAbs : |Real.exp x-1|^2 = (Real.exp x-1)^2 := sq_abs _
    have hL : ‖Complex.exp z-1‖^2 ≤ P+8*Real.exp (2*x)*y^2 := by
      have hh := hSq.trans (hAB |Real.exp x-1| (2*Real.exp x*|y|))
      rw [hpow,hAbs] at hh
      have hP' : 2*(Real.exp x-1)^2 ≤ P := real_exp_rem_ge x
      linarith only [hh,hP']
    have hExp : Real.exp (2*x) ≤ Real.exp 2*Real.exp (4*x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hY := mul_le_mul_of_nonneg_right hExp (sq_nonneg y)
    have hSS : 2*P+4*Real.exp (4*x)*y^2 ≤ S := by nlinarith only [hS,hRange]
    have hSP : P ≤ S := by
      nlinarith only [hSS,hP,mul_nonneg (Real.exp_nonneg (4*x)) (sq_nonneg y)]
    have hSY : 4*Real.exp (4*x)*y^2 ≤ S := by linarith only [hSS,hP]
    have hR := mul_le_mul_of_nonneg_left hSY (show 0 ≤ 2*Real.exp 2 by positivity)
    nlinarith only [hL,hY,hSP,hR,hSnon]
  · have hx' : x < -1 := lt_of_not_ge hx
    have hE : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hT : ‖Complex.exp z-1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_exp,norm_one]
      change Real.exp x+1 ≤ 2
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hT 2
    have hP3 : 3 ≤ P := by dsimp [P]; linarith [Real.exp_nonneg (4*x)]
    have hS6 : 6 ≤ S := by
      nlinarith only [hS,hP3,hRange,mul_nonneg (Real.exp_nonneg (4*x)) (show 0 ≤ 4*y^2 by positivity)]
    have he := mul_nonneg (Real.exp_nonneg 2) hSnon
    nlinarith only [h4,hS6,he]

end SqrtDiffusion.Predictor.NovemberCausal
