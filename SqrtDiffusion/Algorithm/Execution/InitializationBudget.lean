import SqrtDiffusion.Algorithm.Execution.InitializationEntropy
import SqrtDiffusion.Algorithm.Execution.InitializationTransfer
import SqrtDiffusion.Algorithm.ExactAdaptiveController

/-! # The unchanged source initialization coefficient d/(2T) = xi²/(2 C_T W) -/
noncomputable section
namespace SqrtDiffusion.Parameters.Common

/-- The source's initialization contribution, with its original noise variance. -/
def initializationBudget (p : Common) : ℝ := (p.problem.d : ℝ) / (2 * p.T)

theorem initializationBudget_pos (p : Common) : 0 < p.initializationBudget := by
  have hd : (0 : ℝ) < p.problem.d := by exact_mod_cast (by have := p.problem.two_le_d; omega : 0 < p.problem.d)
  exact div_pos hd (mul_pos (by norm_num) p.T_pos)

theorem exp_uMin_sq (p : Common) : (Real.exp p.uMin)^2 = 1 / p.T := by
  rw [pow_two, ← Real.exp_add]
  have he : p.uMin + p.uMin = -Real.log p.T := by unfold uMin; ring
  rw [he, Real.exp_neg, Real.exp_log p.T_pos, one_div]

theorem initializationBudget_eq (p : Common) :
    p.initializationBudget = p.problem.xi^2 / (2 * p.constants.CT * (p.W : ℝ)) := by
  have hd : (p.problem.d : ℝ) ≠ 0 := by
    exact_mod_cast (by have := p.problem.two_le_d; omega : p.problem.d ≠ 0)
  have hW : (p.W : ℝ) ≠ 0 := by exact_mod_cast p.W_pos.ne'
  have hCT : p.constants.CT ≠ 0 := (lt_of_lt_of_le zero_lt_one p.constants.one_le_CT).ne'
  unfold initializationBudget T
  field_simp [hd, hW, hCT, p.problem.xi_pos.ne']

end SqrtDiffusion.Parameters.Common

namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory InformationTheory Channel
open SqrtDiffusion.Probability
open scoped ENNReal
variable (p : Parameters.Common)
variable (μ : Measure (EuclideanSpace ℝ (Fin p.problem.d))) [IsProbabilityMeasure μ]
variable (hμ : MemLp id 2 μ) (hm : ∫ x, ‖x‖^2 ∂μ ≤ (p.problem.d : ℝ))
include hμ hm

/-- Source Assumption Data supplies the actual finite second moment. -/
theorem klDiv_initialization_le :
    klDiv (outputLaw μ p.uMin) (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≤
      ENNReal.ofReal p.initializationBudget := by
  refine (klDiv_outputLaw_initialization_le μ hμ p.uMin).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [p.exp_uMin_sq]
  calc
    (1 / p.T / 2) * (∫ x, ‖x‖^2 ∂μ) ≤ (1 / p.T / 2) * p.problem.d :=
      mul_le_mul_of_nonneg_left hm (by have := p.T_pos; positivity)
    _ = p.initializationBudget := by unfold Parameters.Common.initializationBudget; ring

theorem klDiv_initialization_original_coefficient :
    klDiv (outputLaw μ p.uMin) (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≤
      ENNReal.ofReal (p.problem.xi^2 / (2 * p.constants.CT * (p.W : ℝ))) := by
  rw [← p.initializationBudget_eq]
  exact klDiv_initialization_le p μ hμ hm

theorem initialization_source_distances :
    klDiv (outputLaw μ p.uMin) (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≠ ∞ ∧
      squaredHellinger (outputLaw μ p.uMin) (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≤
        p.initializationBudget ∧
      totalVariationDistance (outputLaw μ p.uMin) (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≤
        Real.sqrt p.initializationBudget :=
  initialization_distance_bounds _ _ p.initializationBudget p.initializationBudget_pos.le
    (klDiv_initialization_le p μ hμ hm)

theorem initialization_source_event (A : Set (EuclideanSpace ℝ (Fin p.problem.d)))
    (hA : MeasurableSet A) :
    |(outputLaw μ p.uMin).real A - (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))).real A| ≤
      Real.sqrt p.initializationBudget :=
  initialization_event_transfer _ _ p.initializationBudget p.initializationBudget_pos.le
    (klDiv_initialization_le p μ hμ hm) A hA

end SqrtDiffusion.Algorithm.Execution
