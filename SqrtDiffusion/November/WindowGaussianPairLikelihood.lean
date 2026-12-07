import SqrtDiffusion.Channel.GaussianLinearMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Real SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Product of the two Gaussian tilt likelihoods, divided by the deterministic
envelope exp(a‖β‖²+ka(‖x‖²+‖y‖²)). The Gaussian g is shared by both copies. -/
def pairTiltLog (a k : ℝ) (β x y g : E) : ℝ :=
  sqrt a * inner ℝ (x+y) g + a * inner ℝ β (x+y) - a*(‖x‖^2+‖y‖^2)/2
    - (a*‖β‖^2 + k*a*(‖x‖^2+‖y‖^2))

theorem pair_tilt_gaussian_moment (a k : ℝ) (β x y : E) (ha : 0≤a) (hk : 0≤k) :
    Integrable (fun g ↦ exp (k*pairTiltLog a k β x y g)) (stdGaussian E) ∧
    (∫ g, exp (k*pairTiltLog a k β x y g) ∂stdGaussian E) ≤ 1 := by
  let S := ‖x‖^2+‖y‖^2
  let B := a*inner ℝ β (x+y)-a*S/2-(a*‖β‖^2+k*a*S)
  have eq : (fun g ↦ exp (k*pairTiltLog a k β x y g)) =
      fun g ↦ exp (k*B)*exp ((k*sqrt a)*inner ℝ (x+y) g) := by
    funext g
    rw [← exp_add]
    congr 1
    dsimp [pairTiltLog,B,S]
    ring
  rw [eq,integral_const_mul,integral_stdGaussian_exp_inner,←exp_add]
  refine ⟨(integrable_stdGaussian_exp_inner _ _).const_mul _,exp_le_one_iff.mpr ?_⟩
  have innerBd (v : E) : 2*inner ℝ β v ≤ ‖β‖^2+‖v‖^2 := by
    nlinarith only [real_inner_le_norm β v,sq_nonneg (‖β‖-‖v‖)]
  have ns : ‖x+y‖^2 ≤ 2*S := by
    have h := (sq_le_sq₀ (norm_nonneg (x+y)) (add_nonneg (norm_nonneg x) (norm_nonneg y))).mpr (norm_add_le x y)
    dsimp [S]
    nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]
  have bc : B ≤ -(k*a*S) := by
    dsimp [B,S]
    rw [inner_add_right]
    nlinarith only [mul_le_mul_of_nonneg_left (innerBd x) ha,mul_le_mul_of_nonneg_left (innerBd y) ha]
  rw [mul_pow,sq_sqrt ha]
  nlinarith only [mul_le_mul_of_nonneg_left bc hk,mul_le_mul_of_nonneg_left ns (mul_nonneg (sq_nonneg k) ha)]

/-- Cost of the part of the normalized likelihood above e, with no
supremum over observation times. The exponent k may be a real confidence. -/
theorem pair_tilt_gaussian_excess (a k : ℝ) (β x y : E) (ha : 0≤a) (hk : 1≤k) :
    let cut := fun g ↦ if 1 < pairTiltLog a k β x y g then exp (pairTiltLog a k β x y g) else 0
    Integrable cut (stdGaussian E) ∧ (∫ g, cut g ∂stdGaussian E) ≤ exp (1-k) := by
  classical
  intro cut
  have data := pair_tilt_gaussian_moment a k β x y ha (zero_le_one.trans hk)
  have ml : Measurable (pairTiltLog a k β x y) := by unfold pairTiltLog;fun_prop
  have mc : Measurable cut := ml.exp.ite (measurableSet_lt measurable_const ml) measurable_const
  have dom (g : E) : cut g ≤ exp (1-k)*exp (k*pairTiltLog a k β x y g) := by
    dsimp [cut]
    split_ifs with hi
    · rw [←exp_add,exp_le_exp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi.le)]
    · positivity
  have cp (g : E) : 0≤cut g := by dsimp [cut];split <;> positivity
  have upper := data.1.const_mul (exp (1-k))
  have integr : Integrable cut (stdGaussian E) := upper.mono' mc.aestronglyMeasurable
    (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (cp g)]; exact dom g)
  refine ⟨integr,(integral_mono integr upper dom).trans ?_⟩
  rw [integral_const_mul]
  simpa using mul_le_mul_of_nonneg_left data.2 (exp_pos (1-k)).le

end SqrtDiffusion.November
