import SqrtDiffusion.November.PersistenceNominalShift

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_centered_exp_integrable (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u : ℝ) (x : E) {γ : ℝ} (hγ : γ≤1/32) :
    Integrable (fun t => exp (γ*‖posteriorFluctuation π₀ u x t‖^2)) (posterior π₀ u x) := by
  apply (integrable_posterior_theta_exp π₀ u x).mono' (by unfold posteriorFluctuation;fun_prop)
  filter_upwards with t
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  unfold posteriorTheta
  nlinarith only [mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖posteriorFluctuation π₀ u x t‖),
    abs_nonneg (inner ℝ (x-posteriorMean π₀ u x) (posteriorFluctuation π₀ u x t))]

/-- Transfer the starting exponential moment to the actual displaced
Euler observation. The numerator retains the negative quadratic likelihood term. -/
theorem persistence_shifted_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s v K : ℝ} (hv : v∈Ioc 0 (1/128:ℝ)) (z δ anchor : E) (p1 : z∈startP1 π₀ s K) :
    let b := exp v
    let m := posteriorMean π₀ s z
    let y := z+(b-1) • m+δ
    let d := anchor-b • m
    (∫ t,exp ((1/1024:ℝ)*‖exp (s+v) • t-anchor‖^2) ∂posterior π₀ (s+v) y)≤
      exp (2*K+64*‖δ‖^2+‖d‖^2/512) := by
  intro b m y d
  let a := b^2-1
  let U := posteriorFluctuation π₀ s z
  let V := fun t : E => exp (s+v) • t-anchor
  let ν := posterior π₀ s z
  let W := fun t => (b-1)*⟪z-m,U t⟫_ℝ+b*⟪δ,U t⟫_ℝ-a*‖U t‖^2/2
  let c := 64*‖δ‖^2+‖d‖^2/512
  have blo : 1≤b := one_le_exp hv.1.le
  have bb : b≤129/128+1/128 := by
    apply (exp_bound_div_one_sub_of_interval hv.1.le (by linarith [hv.2])).trans
    apply (div_le_iff₀ (by linarith [hv.2] : 0<1-v)).mpr
    linarith [hv.2]
  have aa : a≤1/16 := by
    dsimp only [a]
    nlinarith only [mul_le_mul bb bb (exp_pos v).le (by norm_num)]
  have an : 0≤a := by dsimp [a];nlinarith only [blo,sq_nonneg (b-1)]
  obtain ⟨ie,em⟩ := startP1_nominal_moment π₀ p1 (le_rfl (a:=(1/32:ℝ)))
  let S := ∫ t,‖U t‖^2 ∂ν
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ s z 2
  have sj : exp ((1/32)*S)≤exp K := by
    apply le_trans _ em
    dsimp only [S];rw [←integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (lp.norm.integrable_sq.const_mul _) ie
  obtain ⟨eq,lz⟩ := persistence_euler_posterior π₀ s hv.1 z δ
  change posterior π₀ (s+v) y=ν.tilted W at eq
  have slo : 0≤S := integral_nonneg fun _ => sq_nonneg _
  have low : exp (-K)≤∫ t,exp (W t) ∂ν := by
    apply le_trans _ lz
    apply exp_le_exp.mpr
    change -K≤ -(a*S)/2
    nlinarith only [exp_le_exp.mp sj,mul_le_mul_of_nonneg_right aa slo]
  have shift t : V t=b • U t-d := by
    dsimp [V,U,posteriorFluctuation,d,b,m]
    rw [exp_add,smul_sub,smul_smul,mul_comm (exp v)];abel
  have sq t : ‖V t‖^2≤8*‖U t‖^2+2*‖d‖^2 := by
    have bd := norm_sub_le (b • U t) d
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le] at bd
    have bd' : ‖b • U t-d‖≤2*‖U t‖+‖d‖ := bd.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith : b≤2) (norm_nonneg _)) le_rfl)
    rw [shift]
    nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bd',sq_nonneg (2*‖U t‖-‖d‖)]
  have point t : W t+(1/1024:ℝ)*‖V t‖^2≤c+(1/32:ℝ)*posteriorTheta π₀ s z t := by
    have b1' := mul_le_mul_of_nonneg_left (le_abs_self ⟪z-m,U t⟫_ℝ) (sub_nonneg.mpr blo)
    have b2 := mul_le_mul_of_nonneg_left (real_inner_le_norm δ (U t)) (exp_pos v).le
    dsimp only [W,c,posteriorTheta]
    change _≤64*‖δ‖^2+‖d‖^2/512+1/32*(‖U t‖^2+|⟪z-m,U t⟫_ℝ|)
    nlinarith only [b1',mul_le_mul_of_nonneg_right (show b-1≤1/32 by linarith) (abs_nonneg ⟪z-m,U t⟫_ℝ),
      b2,mul_le_mul_of_nonneg_right (show b≤2 by linarith) (mul_nonneg (norm_nonneg δ) (norm_nonneg (U t))),
      sq t,sq_nonneg (8*‖δ‖-‖U t‖/8),mul_nonneg an (sq_nonneg ‖U t‖),sq_nonneg ‖U t‖]
  let f := fun t => (1/1024:ℝ)*‖V t‖^2
  have up : (∫ t,exp ((W+f) t) ∂ν)≤exp (c+K) := by
    rw [exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show (∫ t,exp ((1/32:ℝ)*posteriorTheta π₀ s z t) ∂ν)≤exp K from p1) (exp_pos c).le)
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => (exp_pos _).le)) ((integrable_posterior_theta_exp π₀ s z).const_mul _)
    filter_upwards with t
    change exp (W t+f t)≤exp c*exp _
    rw [←exp_add];exact exp_le_exp.mpr (point t)
  change (∫ t,exp (f t) ∂posterior π₀ (s+v) y)≤_
  rw [eq,integral_exp_tilted]
  apply (div_le_iff₀ ((exp_pos _).trans_le low)).mpr
  apply up.trans
  have aux := mul_le_mul_of_nonneg_left low (exp_pos (2*K+64*‖δ‖^2+‖d‖^2/512)).le
  apply le_trans _ aux
  rw [←exp_add];apply exp_le_exp.mpr
  dsimp only [c];linarith

end SqrtDiffusion.November
