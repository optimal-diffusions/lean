import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullMeanNorm

/-! # Uniform real KL-sum and L2 budgets for the actual finite tested family -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ : ℝ}

theorem one_le_interpolationRemainderConstant_two : 1 ≤ interpolationRemainderConstant 2 := by
  unfold interpolationRemainderConstant
  nlinarith [Real.exp_pos (1+2), sq_nonneg (Real.exp (1+2))]

theorem PositiveTrajectoryTested.sum_kl_toReal_le
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ) :
    (∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) ≤ Q := by
  have hb := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal Q ≠ ∞) hT.kl
  rw [ENNReal.toReal_ofReal hT.Q_nonneg, ENNReal.toReal_sum
    (fun i _ => klDiv_posterior_tested_ne_top prior s z u x i)] at hb
  exact hb

/-- Original-index multiplicity is retained in the KL sum. -/
theorem positiveHullL2Budget_le (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (heps : 3584 * (‖c‖ * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    positiveHullL2Budget prior s z u x σ c (positiveTrajectoryBudget L D Q δ) ≤
      64 * interpolationRemainderConstant 2 * Q := by
  have hC : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hs : ∑ i, (σ i).re ≤ 1 := hσ.sum_re_le.trans (by norm_num)
  have hs0 : 0 ≤ ∑ i, (σ i).re := Finset.sum_nonneg (fun i _ => hσ.re_nonneg i)
  have hk0 : 0 ≤ ∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hb := mul_le_mul hs (hT.sum_kl_toReal_le prior) hk0 (by norm_num : (0:ℝ) ≤ 1)
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ)≤32) hC)
  unfold positiveHullL2Budget
  nlinarith
end SqrtDiffusion.Posterior
