import SqrtDiffusion.November.PersistencePhysicalRetention
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A pointwise secant estimate that uses only the two endpoint densities.
No lower bound on intermediate complex normalizers is needed. -/
theorem persistence_exp_secant (z w : ℂ) :
    ‖Complex.exp z-Complex.exp w‖≤(‖Complex.exp z‖+‖Complex.exp w‖)*‖z-w‖ := by
  by_cases hi : 1≤‖z-w‖
  · exact (norm_sub_le _ _).trans (le_mul_of_one_le_right (add_nonneg (norm_nonneg _) (norm_nonneg _)) hi)
  have small {x y : ℂ} (h : ‖x-y‖≤1) :
      ‖Complex.exp x-Complex.exp y‖≤2*‖Complex.exp y‖*‖x-y‖ := by
    have eq : Complex.exp x-Complex.exp y=Complex.exp y*(Complex.exp (x-y)-1) := by
      rw [mul_sub,←Complex.exp_add,mul_one,show y+(x-y)=x by ring]
    rw [eq,norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg (Complex.exp y))]
  have near := (lt_of_not_ge hi).le
  by_cases ord : ‖Complex.exp w‖≤‖Complex.exp z‖
  · exact (small near).trans (mul_le_mul_of_nonneg_right (by linarith only [ord]) (norm_nonneg _))
  · have h := small (show ‖w-z‖≤1 by rw [norm_sub_rev];exact near)
    rw [norm_sub_rev (Complex.exp w),norm_sub_rev w] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [le_of_not_ge ord]) (norm_nonneg _))

/-- Log density relative to the prior, before dividing by the two
normalizers. Its Gaussian factor is the starting channel likelihood. -/
def persistenceLogDensity (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z : E)
    (t : ℂ) (d : E×E) (x : E) : ℂ :=
  ((-‖z-Real.exp s • x‖^2/2:ℝ):ℂ)+startPicardExponent π₀ s z t d x

theorem persistence_log_density_exp (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z : E)
    (t : ℂ) (d : E×E) (x : E) :
    Complex.exp (persistenceLogDensity π₀ s z t d x)=
      (quadraticWeight (Real.exp s) z x:ℂ)*Complex.exp (startPicardExponent π₀ s z t d x) := by
  rw [persistenceLogDensity,Complex.exp_add,←Complex.ofReal_exp];rfl

/-- The difference of two log weights at two data points eliminates both
normalizers, the quadratic term in the signal and the starting traces. -/
theorem persistence_pair_log_odds (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z w : E)
    (t : ℂ) (d f : E×E) (x y : E) :
    let P := persistenceLogDensity π₀ s
    let u := Real.exp s • x-Real.exp s • y
    P z t d x+P w t f y-(P w t f x+P z t d y)=Complex.exp t*(
      (⟪z-w,u⟫_ℝ:ℂ)+(Complex.exp t-1)*(⟪posteriorMean π₀ s z-posteriorMean π₀ s w,u⟫_ℝ:ℂ)+
      ((⟪d.1-f.1,u⟫_ℝ:ℂ)+Complex.I*(⟪d.2-f.2,u⟫_ℝ:ℂ))) := by
  intro P u
  let X := Real.exp s • x
  let Y := Real.exp s • y
  have odds (a : E) (b : E×E) :
      P a t b x-P a t b y=Complex.exp t*((⟪a,X-Y⟫_ℝ:ℂ)+(Complex.exp t-1)*(⟪posteriorMean π₀ s a,X-Y⟫_ℝ:ℂ)+
      ((⟪b.1,X-Y⟫_ℝ:ℂ)+Complex.I*(⟪b.2,X-Y⟫_ℝ:ℂ)))-Complex.exp (2*t)/2*((‖X‖^2-‖Y‖^2:ℝ):ℂ) := by
    let m := posteriorMean π₀ s a
    have e2 : Complex.exp (2*t)=Complex.exp t^2 := by rw [two_mul,Complex.exp_add,pow_two]
    dsimp only [P,persistenceLogDensity,startPicardExponent,posteriorFluctuation,X,Y]
    simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,
      real_inner_comm (Real.exp s • x) (posteriorMean π₀ s a),real_inner_comm (Real.exp s • y) (posteriorMean π₀ s a)]
    push_cast
    rw [e2];ring
  calc
    _ = (P z t d x-P z t d y)-(P w t f x-P w t f y) := by ring
    _ = _ := by rw [odds,odds];dsimp only [u,X,Y];simp only [inner_sub_left];push_cast;ring

/-- The actual two-start density products are controlled by their endpoint
magnitudes times the difference of their affine complex arguments. -/
theorem persistence_pair_density_difference (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z w : E)
    (t : ℂ) (d f : E×E) (x y : E) :
    let P := fun a b r => Complex.exp (persistenceLogDensity π₀ s a t b r)
    let u := Real.exp s • x-Real.exp s • y
    ‖P z d x*P w f y-P w f x*P z d y‖≤(‖P z d x*P w f y‖+‖P w f x*P z d y‖)*
      ‖Complex.exp t*((⟪z-w,u⟫_ℝ:ℂ)+(Complex.exp t-1)*(⟪posteriorMean π₀ s z-posteriorMean π₀ s w,u⟫_ℝ:ℂ)+
      ((⟪d.1-f.1,u⟫_ℝ:ℂ)+Complex.I*(⟪d.2-f.2,u⟫_ℝ:ℂ)))‖ := by
  intro P u
  have h := persistence_exp_secant (persistenceLogDensity π₀ s z t d x+persistenceLogDensity π₀ s w t f y)
    (persistenceLogDensity π₀ s w t f x+persistenceLogDensity π₀ s z t d y)
  rw [persistence_pair_log_odds π₀ s z w t d f x y,Complex.exp_add,Complex.exp_add] at h
  exact h
end SqrtDiffusion.November
