import SqrtDiffusion.November.WindowGaussianPhysicalObservation

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The regular-start covariance cutoff with all constants explicit.
T is the squared regularity radius. The exponential tail budget also controls
the trace entering the normalizer; no separate trace premise is consumed. -/
theorem window_affine_regular_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u a b k c T K C L A : ℝ) (x anchor : E)
    (ha : 0≤a) (hb : 0<b) (prec : b^2=1+a) (bmax : b^2≤2)
    (hk : 1≤k) (hc : 0<c) (hK : 1≤K) (hL : 1≤L) (hA : 0≤A)
    (radius : 8*K≤c*T) (small : k*a*T≤1) (offset : ‖anchor-posteriorMean π₀ u x‖^2≤T)
    (cal : 8*exp 3*(exp 1*C^2+16/c^2)≤(A/16)^2)
    (iE : Integrable (fun v ↦ exp (c*‖posteriorFluctuation π₀ u x v‖^2)) (posterior π₀ u x))
    (em : (∫ v,exp (c*‖posteriorFluctuation π₀ u x v‖^2) ∂posterior π₀ u x)≤exp K)
    (nominal : covarianceEnergy π₀ u x≤(C*L)^2) :
    let Q := fun g : E ↦ b⁻¹ • (x+a • anchor+sqrt a • g)
    (stdGaussian E).real {g | A*L/16<sqrt (covarianceEnergy π₀ (u+log b) (Q g))} ≤ exp (-k) := by
  let U := posteriorFluctuation π₀ u x
  let ν := posterior π₀ u x
  let S := ∫ v,‖U v‖^2 ∂ν
  have T0 : 0≤T := by by_contra! hn; have := mul_neg_of_pos_of_neg hc hn; linarith
  have ka : 0≤k*a := mul_nonneg (zero_le_one.trans hk) ha
  have kbd : k*a≤c/4 := by
    have t := mul_le_mul_of_nonneg_left (show 8≤c*T by linarith) ka
    nlinarith only [t,mul_le_mul_of_nonneg_left small hc.le,ka]
  have pre := window_affine_covariance_tail π₀ hπ u a b k c T K ((C*L)^2) (A*L/16) x anchor
    ha hb prec hk hc (sq_nonneg _) (by positivity) kbd small (by linarith) iE em nominal
  apply pre
  have iS := (memLp_posteriorFluctuation π₀ u x 2).norm.integrable_sq
  have sj : exp (c*S) ≤ exp K := by
    apply le_trans _ em
    dsimp only [S]
    rw [←integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (iS.const_mul c) iE
  have sT : S≤T := by
    apply le_of_mul_le_mul_left (a := c) _ hc
    linarith only [exp_le_exp.mp sj,radius,hK]
  have aT : a*T≤1 := by nlinarith only [small,mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg ha T0)]
  have s1 := (mul_le_mul_of_nonneg_left sT ha).trans aT
  have o1 := (mul_le_mul_of_nonneg_left offset ha).trans aT
  have b4 : b^4≤4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr bmax) (show 0≤2+b^2 by positivity)]
  have r0 : 0≤16/c^2 := by positivity
  have l2 : 1≤L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have inside : exp 1*(C*L)^2+16/c^2 ≤ (exp 1*C^2+16/c^2)*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left l2 r0]
  have large : 8*exp 3*(exp 1*C^2+16/c^2)*L^2 ≤ (A*L/16)^2 := by
    convert mul_le_mul_of_nonneg_right cal (sq_nonneg L) using 1;ring
  apply le_trans _ large
  change b^4*exp (a*S)*(2*exp 1*(exp (a*‖anchor-posteriorMean π₀ u x‖^2)*(exp 1*(C*L)^2+16/c^2))) ≤ _
  calc
    _ ≤ 4*exp 1*(2*exp 1*(exp 1*((exp 1*C^2+16/c^2)*L^2))) := by
      gcongr
    _ = _ := by rw [show exp 3=exp 1*exp 1*exp 1 by rw [←exp_add,←exp_add];norm_num];ring

end SqrtDiffusion.November
