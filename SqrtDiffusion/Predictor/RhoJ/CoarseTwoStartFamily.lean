import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryCollisionChords
import SqrtDiffusion.Posterior.TwoPointCovariance
import SqrtDiffusion.Posterior.TwoStartHullWeights
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual starting and prior-row auxiliary laws in the combined hull -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The prior array of row zero consists of coincident Euler vertices. -/
def coarseHullVertex (hJ : 2≤J) (s h Cstar : ℝ) (x : EuclideanSpace ℝ ι)
    (n : ℕ) : Option (HullIndex J) → ℝ × EuclideanSpace ℝ ι
  | none => (s,x)
  | some a => (s+3*h,hullAuxPoint prior J s h Cstar (rhoJ cρ J) x
      (coarsePriorCoefficient prior hJ s h x n) a)

def coarseHullVertexLaw (hJ : 2≤J) (s h Cstar : ℝ) (x : EuclideanSpace ℝ ι)
    (n : ℕ) (a : Option (HullIndex J)) : Measure (EuclideanSpace ℝ ι) :=
  Channel.posterior prior (coarseHullVertex cρ prior hJ s h Cstar x n a).1
    (coarseHullVertex cρ prior hJ s h Cstar x n a).2

instance coarseHullVertexLaw_isProbability (hJ : 2≤J) (s h Cstar : ℝ)
    (x : EuclideanSpace ℝ ι) (n : ℕ) (a : Option (HullIndex J)) :
    IsProbabilityMeasure (coarseHullVertexLaw cρ prior hJ s h Cstar x n a) := by
  unfold coarseHullVertexLaw
  infer_instance

/-- The Boolean selects one of the two actual retained starts. -/
def coarseTwoStartLaw (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (i : Bool × Option (HullIndex J)) : Measure (EuclideanSpace ℝ ι) :=
  coarseHullVertexLaw cρ prior hJ s h Cstar (x i.1) n i.2

instance coarseTwoStartLaw_isProbability (hJ : 2≤J) (s h Cstar : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (i : Bool × Option (HullIndex J)) :
    IsProbabilityMeasure (coarseTwoStartLaw cρ prior hJ s h Cstar x n i) := by
  unfold coarseTwoStartLaw
  infer_instance

/-- Positive normalized common-reference densities, with no chosen RN version or zero filler. -/
def coarseTwoStartDensity (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (i : Bool × Option (HullIndex J)) (y : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (llr (coarseTwoStartLaw cρ prior hJ s h Cstar x n i)
    (Channel.posterior prior s (x false)) y)

theorem coarseTwoStartDensity_control (hJ : 2≤J) (s h Cstar : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (i : Bool × Option (HullIndex J)) :
    Measurable (coarseTwoStartDensity cρ prior hJ s h Cstar x n i) ∧
      Integrable (coarseTwoStartDensity cρ prior hJ s h Cstar x n i)
        (Channel.posterior prior s (x false)) ∧
      (∀ y, 0<coarseTwoStartDensity cρ prior hJ s h Cstar x n i y) ∧
      (∫ y, coarseTwoStartDensity cρ prior hJ s h Cstar x n i y
        ∂Channel.posterior prior s (x false))=1 ∧
      coarseTwoStartLaw cρ prior hJ s h Cstar x n i =
        positiveDensityLaw (Channel.posterior prior s (x false))
          (coarseTwoStartDensity cρ prior hJ s h Cstar x n i) := by
  have h01 : Channel.posterior prior s (x false) ≪ coarseTwoStartLaw cρ prior hJ s h Cstar x n i :=
    posterior_absolutelyContinuous_posterior prior _ _ _ _
  have h10 : coarseTwoStartLaw cρ prior hJ s h Cstar x n i ≪ Channel.posterior prior s (x false) :=
    posterior_absolutelyContinuous_posterior prior _ _ _ _
  exact ⟨(measurable_llr _ _).exp,integrable_exp_reverse_llr h01,
    fun _ => Real.exp_pos _,integral_exp_reverse_llr_eq_one h01 h10,
    (positiveWeightMeasure_exp_reverse_llr_eq h01 h10).symm⟩

end SqrtDiffusion.RhoJ
