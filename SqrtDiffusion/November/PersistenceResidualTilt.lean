import SqrtDiffusion.November.PersistenceScheduledWindow
import SqrtDiffusion.November.WindowAffinePosteriorTilt

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Centered update of the nominal scaled signal, under the exact affine likelihood. -/
def persistenceTiltMean (π₀ : Measure E) [IsProbabilityMeasure π₀] (u a : ℝ)
    (x c g : E) : E :=
  let U := posteriorFluctuation π₀ u x
  ∫ t,U t ∂(posterior π₀ u x).tilted (fun t => windowTilt a (c-posteriorMean π₀ u x) g (U t))

theorem persistence_affine_mean (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ₀ : MemLp id 2 π₀)
    {u a b : ℝ} (hb : 0<b) (prec : b^2=1+a) (x y c g : E)
    (obs : b • y=x+a • c+sqrt a • g) :
    posteriorMean π₀ (u+log b) y = b • (posteriorMean π₀ u x+persistenceTiltMean π₀ u a x c g) := by
  let ν := posterior π₀ (u+log b) y
  have hi : Integrable (fun t : E => exp u • t) ν :=
    ((memLp_posterior π₀ (u+log b) y hπ₀).const_smul (exp u)).integrable one_le_two
  have eq : persistenceTiltMean π₀ u a x c g = ∫ t,exp u • t-posteriorMean π₀ u x ∂ν := by
    dsimp only [persistenceTiltMean,ν]
    rw [window_affine_posterior_tilt π₀ u a b x y c g hb prec obs]
    rfl
  rw [eq,integral_sub hi (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul,add_sub_cancel]
  rw [posteriorMean_eq_integral,←integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_smul,exp_add,exp_log hb,mul_comm]

/-- Exact residual for the persistence guide with true cache and true forward ODE. -/
theorem persistence_affine_residual (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η r : ℝ} (hD : 0≤D) (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (z g : E) :
    let v := (1-η)*r
    let b := exp (η*r)
    let a := b^2-1
    let x := startFlow π₀ hD hm s H hH z v
    let c := exp v • posteriorMean π₀ s z
    let y := b⁻¹ • (x+a • c+sqrt a • g)
    (1+η) • posteriorMean π₀ (s+r) y-persistenceForce π₀ hD hm s H η hH z r =
      ((1+η)*b) • persistenceTiltMean π₀ (s+v) a x c g+
      ((1+η)*b-(1-η)*b⁻¹) • (posteriorMean π₀ (s+v) x-c) := by
  intro v b a x c y
  have hb : 0<b := exp_pos _
  have obs : b • y=x+a • c+sqrt a • g := by dsimp only [y];rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  have tm : s+v+log b=s+r := by dsimp [b,v];rw [log_exp];ring
  have eq := persistence_affine_mean (u:=s+v) π₀ (memLp_prior_of_nn_moment π₀ hm) hb (show b^2=1+a by dsimp [a];ring) x y c g obs
  rw [tm] at eq
  rw [eq]
  change (1+η) • (b • _) - (((1+η)*exp r) • posteriorMean π₀ s z+((1-η)*exp (-(η*r))) • (posteriorMean π₀ (s+v) x-c))=_
  have sc : exp r=b*exp v := by dsimp only [b];rw [←exp_add];congr 1;dsimp [v];ring
  rw [sc,exp_neg]
  dsimp only [c]
  module

/-- Explicit drift coefficients valid through the endpoint. -/
theorem persistence_residual_coefficients {η r : ℝ} (he : η∈Icc 0 1) (hr : r∈Icc 0 1) :
    let b := exp (η*r)
    (1+η)*b≤6 ∧ 0≤(1+η)*b-(1-η)*b⁻¹ ∧ (1+η)*b-(1-η)*b⁻¹≤6*η := by
  intro b
  have er : 0≤η*r := mul_nonneg he.1 hr.1
  have ee : η*r≤η := mul_le_of_le_one_right he.1 hr.2
  have eb : b≤3 := (exp_le_exp.mpr (ee.trans he.2)).trans exp_one_lt_three.le
  have eb1 : 1≤b := one_le_exp er
  have inv1 : b⁻¹≤1 := inv_le_one_of_one_le₀ eb1
  have invL : 1-η*r≤b⁻¹ := by
    dsimp only [b];rw [←exp_neg];linarith [add_one_le_exp (-(η*r))]
  have bL : b-1≤3*(η*r) := by
    have h := mul_le_mul_of_nonneg_left invL (exp_pos (η*r)).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right eb er]
  refine ⟨by nlinarith only [eb,eb1,mul_le_mul_of_nonneg_right he.2 (exp_pos (η*r)).le],?_,?_⟩
  · have lo := mul_le_mul_of_nonneg_left inv1 (sub_nonneg.mpr he.2)
    have hi := mul_le_mul_of_nonneg_right eb1 (add_nonneg zero_le_one he.1)
    linarith [he.1]
  · have hb' : b≤1+3*(η*r) := by linarith
    have d := mul_le_mul_of_nonneg_left invL (sub_nonneg.mpr he.2)
    have bb := mul_le_mul_of_nonneg_left eb he.1
    nlinarith only [d,bb,hb',ee,mul_nonneg he.1 er,
      mul_le_mul_of_nonneg_right (show b-1≤2*(η*r) by
        have cv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
          (sub_nonneg.mpr (ee.trans he.2)) er (show 1-η*r+η*r=1 by ring)
        simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at cv
        nlinarith only [cv,mul_le_mul_of_nonneg_left exp_one_lt_three.le er]) zero_le_one]

end SqrtDiffusion.November
