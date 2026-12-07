import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact common-reference natural-parameter exponents -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
variable (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)

/-- Positive real logarithms identify the original finite natural-parameter family.
The common Euler-offset tilt has not been restored in this identity. -/
theorem coarseTwoStartHullDensity_eq_natural_ae :
    coarseTwoStartHullDensity cρ prior hJ s h Cstar x n q lam u =ᵐ[Channel.posterior prior s (x false)]
      normalizedDensity (Channel.posterior prior s (x false))
        (fun y => Complex.exp (∑ i : Bool × Option (HullIndex J),
          twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i *
            (channelTestedExponent prior s (x false)
              (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1
              (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ))) := by
  have he := normalizedDensity_interpolationWeight_posterior_ae prior Finset.univ
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
    (fun i => (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1)
    (fun i => (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2) s (x false)
  have hW : twoPointWeight (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
      (coarseTwoStartDensity cρ prior hJ s h Cstar x n) =
      interpolationWeight Finset.univ (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
        (fun i => llr (coarseTwoStartLaw cρ prior hJ s h Cstar x n i)
          (Channel.posterior prior s (x false))) := by
    funext y
    simp only [twoPointWeight,coarseTwoStartDensity,Real.log_exp,
      interpolationWeight,interpolationExponent]
  change normalizedDensity (Channel.posterior prior s (x false))
    (twoPointWeight (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
      (coarseTwoStartDensity cρ prior hJ s h Cstar x n)) =ᵐ[_] _
  rw [hW]
  exact he

end SqrtDiffusion.RhoJ
