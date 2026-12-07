import SqrtDiffusion.November.PersistenceStartSquareBudget

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem transport_exp_rescale {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω→ℝ) (mU : Measurable U) (hU : ∀ t,0≤U t) {K w : ℝ} (hw : w∈Icc 0 (1/32:ℝ))
    (fi : Integrable (fun t => exp ((1/32:ℝ)*U t)) ν) (fb : (∫ t,exp ((1/32:ℝ)*U t) ∂ν)≤exp K) :
    (∫ t,exp (w*U t) ∂ν)≤exp (32*w*K) := by
  let f := fun t => exp ((1/32:ℝ)*U t)
  let α := 32*w
  have ha : 0≤α := mul_nonneg (by norm_num) hw.1
  have hb : α≤1 := by dsimp [α];linarith [hw.2]
  have fi' : Integrable f ν := fi
  let X := fun t => (1/32:ℝ)*U t
  have point t : exp (w*U t)≤exp (α*K)*((1-α)+α*(exp (-K)*f t)) := by
    have cv := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (X t-K)) (sub_nonneg.mpr hb) ha
      (show 1-α+α=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at cv
    have eq : w*U t=α*K+α*(X t-K) := by dsimp [α,X];ring
    rw [eq,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa only [sub_eq_add_neg,exp_add,show exp (X t)=f t from rfl,mul_comm (f t)] using cv
  have small : Integrable (fun t => exp (w*U t)) ν := by
    apply fi'.mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw.2 (hU t))
  have nu : (∫ t,exp (w*U t) ∂ν) ≤
      ∫ t, exp (α*K)*((1-α)+α*(exp (-K)*f t)) ∂ν :=
    integral_mono small
      (((integrable_const _).add ((fi'.const_mul _).const_mul _)).const_mul _) point
  rw [integral_const_mul,integral_add (integrable_const _) ((fi'.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at nu
  apply nu.trans
  change _ ≤ exp (α*K)
  apply mul_le_of_le_one_right (exp_pos _).le
  have h : exp (-K)*(∫ t,f t ∂ν)≤1 := by
    simpa [f,←exp_add] using mul_le_mul_of_nonneg_left fb (exp_pos (-K)).le
  linarith only [mul_le_mul_of_nonneg_left h ha]



theorem transport_start_theta_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K w : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hw : w∈Icc 0 (1/32:ℝ)) :
    (∫ t,exp (w*posteriorTheta π₀ s z t) ∂posterior π₀ s z)≤exp (32*w*K) := by
  apply transport_exp_rescale (posterior π₀ s z) (posteriorTheta π₀ s z) _ (fun t => add_nonneg (sq_nonneg _) (abs_nonneg _)) hw (integrable_posterior_theta_exp π₀ s z) good
  convert (measurable_posteriorTheta_fixed π₀ s).comp (show Measurable (fun t : E => (z,t)) by fun_prop) using 1
  rfl

theorem transport_complex_envelope (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ)
    (z x : E) (t : ℂ) (d : E×E) {V : ℝ} (ht : ‖t‖≤1/2)
    (hd : ‖d.1‖+‖d.2‖≤V*‖t‖) :
    let B := startPicardExponent π₀ s z t d x
    let C := operatorTrace (posteriorCovariance π₀ s z)
    B.re+|B.im|≤8*‖t‖*(posteriorTheta π₀ s z x+C+V^2) := by
  intro B C
  let U := posteriorFluctuation π₀ s z x
  let R := ⟪z-posteriorMean π₀ s z,U⟫_ℝ
  let Q := ‖U‖^2-C
  let G := ((⟪d.1,U⟫_ℝ:ℂ)+Complex.I*(⟪d.2,U⟫_ℝ:ℂ))
  have g : ‖G‖≤(V*‖t‖)*‖U‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    apply (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans
    rw [←add_mul];exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have ea := Complex.norm_exp_sub_one_le (show ‖t‖≤1 by linarith)
  have et : ‖Complex.exp t‖≤2 := by
    have h := norm_add_le (Complex.exp t-1) 1
    rw [sub_add_cancel,norm_one] at h
    linarith
  have t2 : ‖2*t‖=2*‖t‖ := by rw [norm_mul];norm_num
  have eb := Complex.norm_exp_sub_one_le (x:=2*t) (by rw [t2];linarith)
  rw [t2] at eb
  have ct : 0≤C := trace_posteriorCovariance_nonneg π₀ s z
  have q : |Q|≤‖U‖^2+C := by dsimp [Q];exact abs_sub_le_iff.mpr ⟨by linarith,by nlinarith only [sq_nonneg ‖U‖]⟩
  have b : ‖B‖≤2*‖t‖*|R|+2*((V*‖t‖)*‖U‖)+2*‖t‖*(‖U‖^2+C) := by
    change ‖(Complex.exp t-1)*(R:ℂ)+Complex.exp t*G-(Complex.exp (2*t)-1)/2*(Q:ℂ)‖≤_
    apply (norm_sub_le _ _).trans
    apply add_le_add ((norm_add_le _ _).trans _) _
    · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right ea (abs_nonneg _)) (mul_le_mul et g (norm_nonneg _) (by norm_num))
    · rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
      norm_num
      exact mul_le_mul (by linarith) q (abs_nonneg _) (by positivity)
  have s0 := (le_abs_self B.re).trans (Complex.abs_re_le_norm B)
  have s1 := Complex.abs_im_le_norm B
  change _≤8*‖t‖*(‖U‖^2+|R|+C+V^2)
  nlinarith only [b,s0,s1,mul_nonneg (norm_nonneg t) (sq_nonneg (V-‖U‖)),mul_nonneg (norm_nonneg t) (abs_nonneg R),
    mul_nonneg (norm_nonneg t) ct,mul_nonneg (norm_nonneg t) (sq_nonneg V),mul_nonneg (norm_nonneg t) (sq_nonneg ‖U‖)]
end SqrtDiffusion.November
