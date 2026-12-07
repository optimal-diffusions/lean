import SqrtDiffusion.November.PersistenceSignedArea

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Exponential P1 slack at the smaller precision used by the transport remainder. -/
theorem transport_start_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K w : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hw : w∈Icc 0 (1/32:ℝ)) :
    (∫ t,exp (w*‖posteriorFluctuation π₀ s z t‖^2) ∂posterior π₀ s z)≤exp (32*w*K) := by
  let U := posteriorFluctuation π₀ s z
  let f := fun t => exp ((1/32:ℝ)*‖U t‖^2)
  let α := 32*w
  have ha : 0≤α := mul_nonneg (by norm_num) hw.1
  have hb : α≤1 := by dsimp [α];linarith [hw.2]
  obtain ⟨fi,fb⟩ := startP1_nominal_moment π₀ good (le_rfl (a:=1/32))
  have fi' : Integrable f (posterior π₀ s z) := fi
  let X := fun t => (1/32:ℝ)*‖U t‖^2
  have point t : exp (w*‖U t‖^2)≤exp (α*K)*((1-α)+α*(exp (-K)*f t)) := by
    have cv := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (X t-K)) (sub_nonneg.mpr hb) ha
      (show 1-α+α=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at cv
    have eq : w*‖U t‖^2=α*K+α*(X t-K) := by dsimp [α,X];ring
    rw [eq,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa only [sub_eq_add_neg,exp_add,show exp (X t)=f t from rfl,mul_comm (f t)] using cv
  let ν := posterior π₀ s z
  have nu : (∫ t,exp (w*‖U t‖^2) ∂ν) ≤
      ∫ t, exp (α*K)*((1-α)+α*(exp (-K)*f t)) ∂ν :=
    integral_mono (startP1_nominal_moment π₀ good hw.2).1
      (((integrable_const _).add ((fi'.const_mul _).const_mul _)).const_mul _) point
  rw [integral_const_mul,integral_add (integrable_const _) ((fi'.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at nu
  apply nu.trans
  change _ ≤ exp (α*K)
  apply mul_le_of_le_one_right (exp_pos _).le
  have h : exp (-K)*(∫ t,f t ∂ν)≤1 := by
    simpa [f,U,ν,←exp_add] using mul_le_mul_of_nonneg_left fb (exp_pos (-K)).le
  linarith only [mul_le_mul_of_nonneg_left h ha]


theorem transport_start_trace (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K : ℝ} {z : E} (good : z∈startP1 π₀ s K) :
    operatorTrace (posteriorCovariance π₀ s z)≤32*K := by
  obtain ⟨ie,em⟩ := startP1_nominal_moment π₀ good (le_rfl (a:=1/32))
  have j := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (((memLp_posteriorFluctuation π₀ s z 2).norm.integrable_sq).const_mul (1/32:ℝ)) ie
  rw [integral_const_mul,integral_posteriorFluctuation_norm_sq] at j
  linarith [exp_le_exp.mp (j.trans em)]

theorem transportHS_smul (k : ℝ) (M : E→L[ℝ]E) :
    transportHS (k • M)=k^2*transportHS M := by
  simp only [transportHS_basis _ (EuclideanSpace.basisFun ι ℝ),smul_apply,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem transportHS_covariance (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z : E) :
    transportHS (posteriorCovariance π₀ s z)=covarianceEnergy π₀ s z := by
  rw [transportHS_basis _ (EuclideanSpace.basisFun ι ℝ),covarianceEnergy_eq_sum_norm_sq]

theorem transportHS_add_le (M N : E→L[ℝ]E) :
    transportHS (M+N)≤2*(transportHS M+transportHS N) := by
  let e := EuclideanSpace.basisFun ι ℝ
  simp only [transportHS_basis _ e,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖M (e i)+N (e i)‖^2≤_
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (M (e i)) (N (e i))) 2,
    sq_nonneg (‖M (e i)‖-‖N (e i)‖)]
end SqrtDiffusion.November
