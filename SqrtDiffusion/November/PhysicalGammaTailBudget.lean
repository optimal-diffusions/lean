import SqrtDiffusion.November.PhysicalGammaTailMarkov
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι


theorem physical_gammaTail_budget_of_moment (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u D q : ℝ) (hD : 0<D) (k : ℕ) (hk : exp (2*q)*(∫ z : E × E,
    ‖posteriorFluctuation π₀ u z.1 z.2‖^(2*(k+2)) ∂jointLaw π₀ u) ≤ D^k) :
    exp (2*q)*(∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u)≤1 := by
  have m := physical_gammaTail_markov π₀ u D hD k
  have i := (mul_le_mul_of_nonneg_left m (exp_pos (2*q)).le).trans hk
  apply (mul_le_mul_iff_right₀ (pow_pos hD k)).mp
  rw [mul_one,mul_left_comm]
  exact i

private theorem square_tail_exp_bound {x c D : ℝ} (hx : 0≤x) (hc : 0<c) (ht : D<x) :
    x^2≤(8/c^2*exp (-c*D/2))*exp (c*x) := by
  have e := Real.pow_div_factorial_le_exp (c*x/2) (show 0≤c*x/2 by positivity) 2
  norm_num [Nat.factorial] at e
  have pol : x^2≤8/c^2*exp (c*x/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
    nlinarith only [e]
  have mon : c*x/2≤-c*D/2+c*x := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr ht.le)]
  rw [mul_assoc,←exp_add]
  exact pol.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr mon) (by positivity))

open scoped ProbabilityTheory in
/-- The unconditional joint exponential moment actually proved inside the
intrinsic-dimension lemma is sufficient for the truncated fourth moment. -/
theorem physical_gammaTail_budget_of_exponential (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u D q c : ℝ) (hc : 0<c) :
    let U := fun p : E × E ↦ posteriorFluctuation π₀ u p.1 p.2
    let Θ := fun p : E × E ↦ ‖U p‖^2+|⟪p.1-posteriorMean π₀ u p.1,U p⟫_ℝ|
    let j := jointLaw π₀ u
    Integrable (fun p ↦ exp (c*Θ p)) j →
    (exp (2*q)*((8/c^2*exp (-c*D/2))*(∫ p,exp (c*Θ p) ∂j))≤1) →
    exp (2*q)*(∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u)≤1 := by
  intro U Θ j ie budget
  let R := fun p : E × E ↦ if D<‖U p‖^2 then ‖U p‖^4 else 0
  have mu : Measurable U := (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have it : Integrable R j := (integrable_joint_fluctuation_moment π₀ u 4).indicator (measurableSet_lt measurable_const (mu.norm.pow_const 2))
  have ii := it
  change Integrable R (jointLaw π₀ u) at ii
  rw [←posterior_disintegration π₀ u] at ii
  have eq : (∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u)=∫ p,R p ∂j := by
    change _=∫ p,R p ∂jointLaw π₀ u
    rw [←posterior_disintegration,Measure.integral_compProd ii]
    rfl
  let K := 8/c^2*exp (-c*D/2)
  have kpos : 0≤K := by dsimp only [K];positivity
  have bound (p) : R p≤K*exp (c*Θ p) := by
    dsimp only [R];split
    · rename_i h
      have a := square_tail_exp_bound (sq_nonneg ‖U p‖) hc h
      rw [←pow_mul] at a
      apply a.trans
      apply mul_le_mul_of_nonneg_left _ kpos
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc.le)
    · exact mul_nonneg kpos (exp_pos _).le
  rw [eq]
  apply LE.le.trans _ budget
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [←integral_const_mul]
  exact integral_mono it (ie.const_mul K) bound

/-- Exact threshold for the joint exponential estimate of the posterior
moment appendix, where logMass is its deterministic exponent C d★. -/
theorem physical_gammaTail_of_intrinsic_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u D q c logMass : ℝ) (hc : 0<c)
    (cut : 2*q+log (8/c^2)+logMass≤c*D/2) :
    let U := fun p : E × E ↦ posteriorFluctuation π₀ u p.1 p.2
    let Θ := fun p : E × E ↦ ‖U p‖^2+|⟪p.1-posteriorMean π₀ u p.1,U p⟫_ℝ|
    let j := jointLaw π₀ u
    Integrable (fun p ↦ exp (c*Θ p)) j →
    ((∫ p,exp (c*Θ p) ∂j)≤exp logMass) →
    exp (2*q)*(∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u)≤1 := by
  intro U Θ j hi hm
  apply physical_gammaTail_budget_of_exponential π₀ u D q c hc hi
  have kpos : 0<8/c^2 := by positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (mul_nonneg kpos.le (exp_pos _).le)) (exp_pos (2*q)).le).trans
  conv_lhs => rw [←exp_log kpos]
  rw [←exp_add,←exp_add,←exp_add,exp_le_one_iff]
  linarith only [cut]

end SqrtDiffusion.November
