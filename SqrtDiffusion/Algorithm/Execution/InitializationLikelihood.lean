import SqrtDiffusion.Channel.Posterior
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The actual Gaussian channel likelihood ratio

The prior may be singular and need not be centered. These density identities
require only a finite prior; second moments enter the later entropy integral.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Channel
open scoped ENNReal RealInnerProductSpace
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Log likelihood of the shifted joint relative to the same prior times standard noise. -/
def initializationJointLogRatio (a : ℝ) (p : E × E) : ℝ :=
  inner ℝ (a • p.1) p.2 - ‖a • p.1‖ ^ 2 / 2

theorem measurable_initializationJointLogRatio (a : ℝ) :
    Measurable (initializationJointLogRatio (ι := ι) a) := by
  unfold initializationJointLogRatio
  fun_prop

theorem initializationJointLogRatio_shear (a : ℝ) (p : E × E) :
    initializationJointLogRatio a (p.1, a • p.1 + p.2) =
      inner ℝ (a • p.1) p.2 + (a ^ 2 / 2) * ‖p.1‖ ^ 2 := by
  simp only [initializationJointLogRatio, inner_add_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The actual joint is a density tilt of the original prior/noise product. -/
theorem scaledJoint_eq_withDensity_initialization (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) :
    scaledJoint μ a = (μ.prod (stdGaussian E)).withDensity
      (fun p => ENNReal.ofReal (Real.exp (initializationJointLogRatio a p))) := by
  rw [scaledJoint, signal_joint_eq_withDensity, stdGaussian_eq_withDensity,
    prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop)
      ((measurable_initializationJointLogRatio a).exp.ennreal_ofReal)]
  congr 1
  funext p
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real]
  unfold initializationJointLogRatio
  rw [real_inner_comm (a • p.1) p.2]
  ring

theorem scaledJoint_absolutelyContinuous_initialization (μ : Measure E)
    [IsFiniteMeasure μ] (a : ℝ) : scaledJoint μ a ≪ μ.prod (stdGaussian E) := by
  rw [scaledJoint_eq_withDensity_initialization]
  exact withDensity_absolutelyContinuous _ _

theorem scaledJoint_rnDeriv_initialization (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) :
    (scaledJoint μ a).rnDeriv (μ.prod (stdGaussian E)) =ᵐ[μ.prod (stdGaussian E)]
      fun p => ENNReal.ofReal (Real.exp (initializationJointLogRatio a p)) := by
  rw [scaledJoint_eq_withDensity_initialization]
  exact Measure.rnDeriv_withDensity _ ((measurable_initializationJointLogRatio a).exp.ennreal_ofReal)

/-- The actual LLR, with its a.e. statement under the first KL measure. -/
theorem scaledJoint_llr_initialization (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) :
    llr (scaledJoint μ a) (μ.prod (stdGaussian E)) =ᵐ[scaledJoint μ a]
      initializationJointLogRatio a := by
  filter_upwards [(scaledJoint_absolutelyContinuous_initialization μ a).ae_le
    (scaledJoint_rnDeriv_initialization μ a)] with p hp
  simp only [llr_def, hp, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end SqrtDiffusion.Algorithm.Execution
