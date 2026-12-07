import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Parameters.CoarseAuxiliaryCollisionBudget
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal equal-time auxiliary segments and old-prefix displacement
These are the actual source perturbations, with the original scale used once. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

/-- The literal segment from the Euler look-ahead point to an original auxiliary point. -/
def coarseAuxiliarySegment (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :=
  eulerMap prior s (3*h) x+θ • coarseAuxPerturbation cρ prior hJ s h Cstar k x

@[simp] theorem coarseAuxiliarySegment_zero (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) :
    coarseAuxiliarySegment cρ prior hJ s h Cstar k 0 x=eulerMap prior s (3*h) x := by
  simp [coarseAuxiliarySegment]

@[simp] theorem coarseAuxiliarySegment_one (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) :
    coarseAuxiliarySegment cρ prior hJ s h Cstar k 1 x=coarsePotentialPoint cρ hJ prior s h Cstar x k := by
  simp only [coarseAuxiliarySegment,one_smul,← coarsePotentialPoint_eq_euler_add]

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Current old row included: k0<=m, not only completed earlier auxiliary rows. -/
theorem coarseAuxPerturbation_prefix_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z‖≤coarseTrajectoryDelta J b h L Cstar := by
  have ht := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0.val hk0
  have hd := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k0.val ht k0 rfl a
  have he : channelPosteriorPairDisplacement prior s (s+3*h) z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (k0,a))=
      coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z := by
    unfold channelPosteriorPairDisplacement coarseAuxPerturbation eulerMap
    rw [add_sub_cancel_left]
    abel
  rwa [he] at hd

/-- Segment scaling is retained explicitly, including the Euler endpoint θ=0. -/
theorem coarseAuxPerturbation_prefix_smul_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : 0≤θ) :
    ‖θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z‖≤θ*coarseTrajectoryDelta J b h L Cstar := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (coarseAuxPerturbation_prefix_norm cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0 hk0 a) hθ

end SqrtDiffusion.RhoStar
