import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual next auxiliary displacement is derived from the old Picard row -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]
variable (Cstar b d1 L : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

/-- Exactly one multiplication by Cstar*h*J²*rho^r is applied to the sampled coefficient. -/
theorem coarsePicardAux_displacement_le (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePicardCoefficient prior hJ s h z k) a)‖ ≤
      coarseTrajectoryDelta J b h L Cstar := by
  rw [hullAuxPoint_displacement, norm_smul]
  have hh := p.step_pos
  have hC0 : 0 ≤ Cstar := by linarith
  have hsc : ‖hullAuxSign a.2 * (((J*J:ℕ):ℝ)*(h*Cstar*(rhoJ cρ J)^a.1.2.val))‖ =
      (Cstar*h*(J:ℝ)^2)*(rhoJ cρ J)^a.1.2.val := by
    have hm : 0 ≤ (((J*J:ℕ):ℝ)*(h*Cstar*(rhoJ cρ J)^a.1.2.val)) := by positivity
    cases ha : a.2 <;> simp only [hullAuxSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hm]
    all_goals push_cast; ring
  rw [hsc]
  calc _ = (Cstar*h*(J:ℝ)^2)*((rhoJ cρ J)^a.1.2.val*
          ‖coarsePicardCoefficient prior hJ s h z k a.1.1 a.1.2‖) := by ring
       _ ≤ (Cstar*h*(J:ℝ)^2)*(54*coarseTrajectoryFieldBound J b L) :=
          mul_le_mul_of_nonneg_left
            (coarsePicardCoefficient_bound cρ prior hJ s h z Cstar b d1 L p h3 hC k hT a.1.1 a.1.2)
            (by positivity)
       _ = _ := coarseTrajectoryDelta_eq_scaled_field J b h L Cstar

/-- Every original executed auxiliary address is the same point, with its old kth array. -/
theorem coarsePotentialPoint_displacement_le (kk : Fin J) (hk : k = kk.val) (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (kk,a))‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
  rw [coarsePotentialPoint_source, ← coarsePicardCoefficient_eq_potential prior hJ s h z kk, ← hk]
  exact coarsePicardAux_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k hT a

end SqrtDiffusion.RhoStar
