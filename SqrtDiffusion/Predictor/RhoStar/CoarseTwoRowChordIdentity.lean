import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowFamily
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordAffine
import SqrtDiffusion.Posterior.TwoRowHullWeights
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowChordIdentity
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal same-start spatial chords between two actual Picard rows

The polynomial exponent identity is pointwise. Density normalization below is
an algebraic identity; genuine raw integrability and denominator nonvanishing
are separately derived from the original finite prefix in the control module.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Posterior Predictor
open scoped BigOperators RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- A single common Euler term remains after splitting the two auxiliary families. -/
theorem coarseTwoRow_chord_exponent (Cstar : ℝ) (hh : 0<h) (hC : 0<Cstar)
    (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)
    (hweight : hullTotalWeight s h u≠0) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s x (coarseTwoRowChordParameter prior hJ s h x rows q lam u) y =
      ∑ i : Bool × HullIndex J,
        twoRowHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i *
          ((trajTestedExponent prior s x (fun _ => s+3*h)
            (coarseTwoRowPoint cρ prior hJ s h Cstar x rows) i y : ℝ):ℂ)+
      hullEulerOffset s h u *
        ((⟪x-Channel.posteriorMean prior s x,Channel.posteriorFluctuation prior s x y⟫:ℝ):ℂ) := by
  have he (side : Bool) := hull_exponent_representation prior (by omega : J≠0) s hh hC
    (rhoJ_pos cρ J) q u hweight x (coarsePriorCoefficient prior hJ s h x (rows side)) y
  change eulerTiltExponent (u-(s:ℂ)) (coarseTwoRowChordParameter prior hJ s h x rows q lam u).2
    (x-Channel.posteriorMean prior s x) (Channel.posteriorFluctuation prior s x y)=_
  rw [coarseTwoRowChordParameter_displacement,add_comm ((1-(lam:ℂ)) • _) ((lam:ℂ) • _),
    eulerTiltExponent_affine]
  change (lam:ℂ)*channelComplexTiltExponent prior s x
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows true)) u) y+
    (1-(lam:ℂ))*channelComplexTiltExponent prior s x
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows false)) u) y=_
  rw [he false,he true]
  conv_rhs =>
    arg 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,twoRowHullWeight,coarseTwoRowPoint,trajTestedExponent,hullTestedTime]
  simp only [trajTestedExponent,hullTestedTime]
  simp_rw [Complex.ofReal_sub,Complex.ofReal_one,mul_assoc]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  ring

/-- The actual channel density equals the normalized centered hull density algebraically.
No convergence or nonzero-denominator assertion is inferred from this equality. -/
theorem coarseTwoRow_chord_density_eq (Cstar : ℝ) (hh : 0<h) (hC : 0<Cstar)
    (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) (hweight : hullTotalWeight s h u≠0) :
    hullLikelihood prior s x (fun _ : Bool × HullIndex J => s+3*h)
      (coarseTwoRowPoint cρ prior hJ s h Cstar x rows)
      (twoRowHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam) (hullEulerOffset s h u) =
      channelComplexTiltDensity prior s x (coarseTwoRowChordParameter prior hJ s h x rows q lam u) :=
  hullLikelihood_eq_channelComplexTiltDensity prior s x _ _ _ _ _
    (coarseTwoRow_chord_exponent cρ prior hJ s h x Cstar hh hC rows q lam u hweight)

end SqrtDiffusion.RhoStar
