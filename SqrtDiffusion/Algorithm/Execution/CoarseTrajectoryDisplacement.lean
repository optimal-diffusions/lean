import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryRows

/-! # The actual next auxiliary displacement is derived from the old Picard row -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable (Cstar b d1 L : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (26/25) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

/-- Exactly one multiplication by Cstar*h*J²*rho^r is applied to the sampled coefficient. -/
theorem coarsePicardAux_displacement_le (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (hullAuxPoint prior J s h Cstar (26/25) z (coarsePicardCoefficient prior hJ s h z k) a)‖ ≤
      coarseTrajectoryDelta J b h L Cstar := by
  rw [hullAuxPoint_displacement, norm_smul]
  have hh := p.step_pos
  have hC0 : 0 ≤ Cstar := by linarith
  have hsc : ‖hullAuxSign a.2 * (((J*J:ℕ):ℝ)*(h*Cstar*(26/25:ℝ)^a.1.2.val))‖ =
      (Cstar*h*(J:ℝ)^2)*(26/25:ℝ)^a.1.2.val := by
    have hm : 0 ≤ (((J*J:ℕ):ℝ)*(h*Cstar*(26/25:ℝ)^a.1.2.val)) := by positivity
    cases ha : a.2 <;> simp only [hullAuxSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hm]
    all_goals push_cast; ring
  rw [hsc]
  calc _ = (Cstar*h*(J:ℝ)^2)*((26/25:ℝ)^a.1.2.val*
          ‖coarsePicardCoefficient prior hJ s h z k a.1.1 a.1.2‖) := by ring
       _ ≤ (Cstar*h*(J:ℝ)^2)*(54*coarseTrajectoryFieldBound J b L) :=
          mul_le_mul_of_nonneg_left
            (coarsePicardCoefficient_bound prior hJ s h z Cstar b d1 L p h3 hC k hT a.1.1 a.1.2)
            (by positivity)
       _ = _ := coarseTrajectoryDelta_eq_scaled_field J b h L Cstar

/-- Every original executed auxiliary address is the same point, with its old kth array. -/
theorem coarsePotentialPoint_displacement_le (kk : Fin J) (hk : k = kk.val) (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (coarsePotentialPoint hJ prior s h Cstar z (kk,a))‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
  rw [coarsePotentialPoint_source, ← coarsePicardCoefficient_eq_potential prior hJ s h z kk, ← hk]
  exact coarsePicardAux_displacement_le prior hJ s h z Cstar b d1 L p h3 hC k hT a

/-- Covariance-CLM Frobenius control is an exported matrix identity, without a derivative premise. -/
theorem canonicalCoarsePicard_covariance_clm (q : Fin J) {t : ℝ}
    (ht : t ∈ directCoarsePanel J s h q) :
    clmFrobeniusSq (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h k t z)) ≤
      (7584*L)^2 := by
  have hb := canonicalCoarsePicard_covariance prior hJ s h z Cstar b d1 L p h3 hC k hT q ht
  have hs := Real.sq_sqrt (show 0 ≤ frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior hJ s h k t z)) by unfold frobeniusSq; positivity)
  have hnon := Real.sqrt_nonneg (frobeniusSq (channelCovarianceMatrix prior t
    (canonicalCoarsePicard prior hJ s h k t z)))
  rw [clmFrobeniusSq_posteriorCovariance]
  change frobeniusSq (channelCovarianceMatrix prior t (canonicalCoarsePicard prior hJ s h k t z)) ≤ _
  nlinarith
end SqrtDiffusion.Algorithm.Execution
