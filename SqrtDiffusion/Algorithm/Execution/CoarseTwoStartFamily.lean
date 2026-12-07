import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryCollisionChords
import SqrtDiffusion.Posterior.TwoPointCovariance
import SqrtDiffusion.Posterior.TwoStartHullWeights

/-! # Actual starting and prior-row auxiliary laws in the combined hull -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The prior array of row zero consists of coincident Euler vertices. -/
def coarseHullVertex (hJ : 2≤J) (s h Cstar : ℝ) (x : EuclideanSpace ℝ ι)
    (n : ℕ) : Option (HullIndex J) → ℝ × EuclideanSpace ℝ ι
  | none => (s,x)
  | some a => (s+3*h,hullAuxPoint prior J s h Cstar (26/25) x
      (coarsePriorCoefficient prior hJ s h x n) a)

def coarseHullVertexLaw (hJ : 2≤J) (s h Cstar : ℝ) (x : EuclideanSpace ℝ ι)
    (n : ℕ) (a : Option (HullIndex J)) : Measure (EuclideanSpace ℝ ι) :=
  Channel.posterior prior (coarseHullVertex prior hJ s h Cstar x n a).1
    (coarseHullVertex prior hJ s h Cstar x n a).2

instance coarseHullVertexLaw_isProbability (hJ : 2≤J) (s h Cstar : ℝ)
    (x : EuclideanSpace ℝ ι) (n : ℕ) (a : Option (HullIndex J)) :
    IsProbabilityMeasure (coarseHullVertexLaw prior hJ s h Cstar x n a) := by
  unfold coarseHullVertexLaw
  infer_instance

/-- The Boolean selects one of the two actual retained starts. -/
def coarseTwoStartLaw (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (i : Bool × Option (HullIndex J)) : Measure (EuclideanSpace ℝ ι) :=
  coarseHullVertexLaw prior hJ s h Cstar (x i.1) n i.2

instance coarseTwoStartLaw_isProbability (hJ : 2≤J) (s h Cstar : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (i : Bool × Option (HullIndex J)) :
    IsProbabilityMeasure (coarseTwoStartLaw prior hJ s h Cstar x n i) := by
  unfold coarseTwoStartLaw
  infer_instance

/-- Positive normalized common-reference densities, with no chosen RN version or zero filler. -/
def coarseTwoStartDensity (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (i : Bool × Option (HullIndex J)) (y : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (llr (coarseTwoStartLaw prior hJ s h Cstar x n i)
    (Channel.posterior prior s (x false)) y)

theorem coarseTwoStartDensity_control (hJ : 2≤J) (s h Cstar : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (i : Bool × Option (HullIndex J)) :
    Measurable (coarseTwoStartDensity prior hJ s h Cstar x n i) ∧
      Integrable (coarseTwoStartDensity prior hJ s h Cstar x n i)
        (Channel.posterior prior s (x false)) ∧
      (∀ y, 0<coarseTwoStartDensity prior hJ s h Cstar x n i y) ∧
      (∫ y, coarseTwoStartDensity prior hJ s h Cstar x n i y
        ∂Channel.posterior prior s (x false))=1 ∧
      coarseTwoStartLaw prior hJ s h Cstar x n i =
        positiveDensityLaw (Channel.posterior prior s (x false))
          (coarseTwoStartDensity prior hJ s h Cstar x n i) := by
  have h01 : Channel.posterior prior s (x false) ≪ coarseTwoStartLaw prior hJ s h Cstar x n i :=
    posterior_absolutelyContinuous_posterior prior _ _ _ _
  have h10 : coarseTwoStartLaw prior hJ s h Cstar x n i ≪ Channel.posterior prior s (x false) :=
    posterior_absolutelyContinuous_posterior prior _ _ _ _
  exact ⟨(measurable_llr _ _).exp,integrable_exp_reverse_llr h01,
    fun _ => Real.exp_pos _,integral_exp_reverse_llr_eq_one h01 h10,
    (positiveWeightMeasure_exp_reverse_llr_eq h01 h10).symm⟩

theorem card_coarseTwoStartFamily : Fintype.card (Bool × Option (HullIndex J))=2+4*J^2 := by
  simp [HullIndex, Fintype.card_prod, Fintype.card_option]
  ring

end SqrtDiffusion.Algorithm.Execution
