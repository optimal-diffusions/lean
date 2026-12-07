import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact common-reference natural-parameter exponents -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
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

end SqrtDiffusion.RhoStar
