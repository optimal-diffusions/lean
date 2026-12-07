import SqrtDiffusion.November.PersistenceResidualTilt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def persistenceTiltNumerator (π₀ : Measure E) [IsProbabilityMeasure π₀] (u a : ℝ) (x c g : E) : E :=
  let U := posteriorFluctuation π₀ u x
  ∫ t,exp (windowTilt a (c-posteriorMean π₀ u x) g (U t)) • U t ∂posterior π₀ u x

/-- Under P1, the denominator is controlled for every Gaussian observation.
Only the single unnormalized numerator needs a sharp Gaussian estimate. -/
theorem persistence_tilt_denominator (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u a K : ℝ} (x c g : E) (ha : 0≤a) (p1 : x∈startP1 π₀ u K) (small : 32*a*K≤1) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    let Z := ∫ t,exp (windowTilt a (c-posteriorMean π₀ u x) g (U t)) ∂ν
    exp (-1)≤Z ∧ persistenceTiltMean π₀ u a x c g=Z⁻¹ • persistenceTiltNumerator π₀ u a x c g ∧
      ‖persistenceTiltMean π₀ u a x c g‖≤3*‖persistenceTiltNumerator π₀ u a x c g‖ := by
  intro U ν Z
  let S := ∫ t,‖U t‖^2 ∂ν
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  obtain ⟨ie,em⟩ := startP1_nominal_moment π₀ p1 (le_rfl (a:=(1/32:ℝ)))
  have sj : exp ((1/32)*S)≤exp K := by
    apply le_trans _ em
    dsimp only [S];rw [←integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (lp.norm.integrable_sq.const_mul _) ie
  have lo := (window_tilt_normalizer ν U mU lp (integral_posteriorFluctuation π₀ u x) a
    (c-posteriorMean π₀ u x) g ha).2
  have hZ : exp (-1)≤Z := by
    apply le_trans _ lo
    apply exp_le_exp.mpr
    change -1≤ -a*S/2
    nlinarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mp sj) ha,small]
  have id : persistenceTiltMean π₀ u a x c g=Z⁻¹ • persistenceTiltNumerator π₀ u a x c g := by
    unfold persistenceTiltMean persistenceTiltNumerator
    rw [integral_tilted,←integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_smul,div_eq_inv_mul]
  have iz : Z⁻¹≤3 := by
    have ep : 0<exp (-1) := exp_pos _
    have le := inv_anti₀ ep hZ
    rw [←exp_neg,neg_neg] at le
    exact le.trans exp_one_lt_three.le
  refine ⟨hZ,id,?_⟩
  rw [id,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ((exp_pos _).le.trans hZ))]
  exact mul_le_mul_of_nonneg_right iz (norm_nonneg _)

/-- The Gaussian pair contraction of the *uncentered likelihood weights*.
Subtracting 1 in the zero-anchor case leaves the covariance-scale kernel
X(exp(aX)-1), where X is the inner product of the two nominal draws. -/
theorem persistence_likelihood_pair (a : ℝ) (ha : 0≤a) (β x y : E) :
    let W := fun g : E => exp (windowTilt a β g x)*exp (windowTilt a β g y)
    Integrable W (stdGaussian E) ∧
      (∫ g,W g ∂stdGaussian E)=exp (a*⟪x,y⟫_ℝ+a*⟪β,x+y⟫_ℝ) := by
  intro W
  let C := a*⟪β,x+y⟫_ℝ-a*(‖x‖^2+‖y‖^2)/2
  have e : W=fun g => exp C*exp (sqrt a*⟪x+y,g⟫_ℝ) := by
    funext g
    dsimp only [W,windowTilt,C]
    simp only [←exp_add,inner_add_left,inner_add_right]
    congr 1;ring
  rw [e,integral_const_mul,integral_stdGaussian_exp_inner,←exp_add]
  refine ⟨(integrable_stdGaussian_exp_inner _ _).const_mul _,?_⟩
  congr 1
  dsimp only [C]
  rw [sq_sqrt ha,norm_add_sq_real]
  ring

end SqrtDiffusion.November
