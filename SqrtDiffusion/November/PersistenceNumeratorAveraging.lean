import SqrtDiffusion.November.PersistenceNumeratorSecondMoment

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_persistenceTiltNumerator (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u a : ℝ) (x c : E) : Measurable (persistenceTiltNumerator π₀ u a x c) := by
  let U := posteriorFluctuation π₀ u x
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  let f := fun z : E×E => exp (windowTilt a (c-posteriorMean π₀ u x) z.1 (U z.2)) • U z.2
  have mf : Measurable f := by dsimp only [f,windowTilt];fun_prop
  exact (mf.stronglyMeasurable.integral_prod_right' (ν:=posterior π₀ u x)).measurable

theorem persistence_numerator_anchor_shift (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u a : ℝ) (x c g : E) (ha : 0≤a) :
    let m := posteriorMean π₀ u x
    persistenceTiltNumerator π₀ u a x c g=persistenceTiltNumerator π₀ u a x m (g+sqrt a • (c-m)) := by
  intro m
  unfold persistenceTiltNumerator
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  change windowTilt a (c-m) g _=windowTilt a (m-m) (g+sqrt a • (c-m)) _
  simp only [windowTilt,sub_self,inner_zero_left,mul_zero,add_zero,inner_add_right,real_inner_smul_right]
  rw [real_inner_comm (c-m)]
  nlinarith only [congrArg (· * ⟪c-m,posteriorFluctuation π₀ u x t⟫_ℝ) (sq_sqrt ha)]

/-- Mehler averaging lowers precision t to a in the vector numerator itself.
The vector Fubini interchange is discharged from the exact scalar Gaussian MGF. -/
theorem persistence_numerator_mehler (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {a t ρ σ : ℝ} (ha : 0≤a) (ht : 0≤t) (r : sqrt t*ρ=sqrt a) (s : t*σ^2=t-a)
    (u : ℝ) (x g : E) :
    let m := posteriorMean π₀ u x
    let N := fun k => persistenceTiltNumerator π₀ u k x m
    (∫ w,N t (ρ • g+σ • w) ∂stdGaussian E)=N a g := by
  intro m N
  let U := posteriorFluctuation π₀ u x
  let ν := posterior π₀ u x
  let G := stdGaussian E
  let W := fun (v w : E) => exp (windowTilt t 0 (ρ • g+σ • w) (U v))
  let A := fun v => exp (windowTilt a 0 g (U v))
  let F := fun z : E×E => W z.1 z.2 • U z.1
  have mu : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have mf : Measurable F := by dsimp only [F,W,windowTilt];fun_prop
  have row v : Integrable (W v) G ∧ (∫ w,W v w ∂G)=A v := by
    let B := sqrt a*⟪U v,g⟫_ℝ-t*‖U v‖^2/2
    have e : W v=fun w => exp B*exp ((sqrt t*σ)*⟪U v,w⟫_ℝ) := by
      funext w
      dsimp only [W,windowTilt,B]
      rw [←exp_add,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      simp only [inner_zero_left,mul_zero,add_zero]
      congr 1
      nlinarith only [congrArg (· * ⟪U v,g⟫_ℝ) r]
    rw [e,integral_const_mul,integral_stdGaussian_exp_inner,←exp_add]
    refine ⟨(integrable_stdGaussian_exp_inner _ _).const_mul _,?_⟩
    dsimp only [A,windowTilt,B]
    rw [mul_pow,sq_sqrt ht,s,inner_zero_left,mul_zero,add_zero]
    congr 1;ring
  have high v : A v≤exp (‖g‖^2/2) := by
    apply exp_le_exp.mpr
    simp only [windowTilt,inner_zero_left,mul_zero,add_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm (U v) g) (sqrt_nonneg a),
      sq_nonneg (sqrt a*‖U v‖-‖g‖),congrArg (·*‖U v‖^2) (sq_sqrt ha)]
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have i : Integrable F (ν.prod G) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun v => (row v).1.smul_const (U v)),?_⟩
    apply ((lp.integrable one_le_two).norm.const_mul (exp (‖g‖^2/2))).mono' mf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with v
    have id w : ‖F (v,w)‖=W v w*‖U v‖ := by dsimp only [F];rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    simp_rw [id]
    rw [integral_mul_const,(row v).2,Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (high v) (norm_nonneg _)
  have one w : (∫ v,F (v,w) ∂ν)=N t (ρ • g+σ • w) := by simp only [F,W,N,persistenceTiltNumerator,m,sub_self,U,ν]
  calc
    _ = ∫ w,(∫ v,F (v,w) ∂ν) ∂G := integral_congr_ae (ae_of_all _ (fun w => (one w).symm))
    _ = ∫ v,(∫ w,F (v,w) ∂G) ∂ν := (integral_prod_symm F i).symm.trans (integral_prod F i)
    _ = ∫ v,A v • U v ∂ν := by
      apply integral_congr_ae
      filter_upwards with v
      change (∫ w,W v w • U v ∂G)=_
      rw [integral_smul_const,(row v).2]
    _ = _ := by simp only [N,persistenceTiltNumerator,m,sub_self,U,ν,A]

end SqrtDiffusion.November
