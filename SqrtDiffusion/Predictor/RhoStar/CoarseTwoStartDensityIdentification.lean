import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Posterior.NormalizedExponentRestoration
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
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
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact raw weights, partitions, and normalized densities of the spatial chord -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
variable (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)

/-- The unnormalized common-reference finite-family exponential, before Euler restoration. -/
def coarseTwoStartNaturalWeight (y : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (∑ i : Bool × Option (HullIndex J),
    twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i *
      (channelTestedExponent prior s (x false)
        (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1
        (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ))

/-- Every raw normalization factor is explicit; none of these is a moment surrogate. -/
structure CoarseTwoStartDensityIdentification (P : EulerTiltParameter ι) : Prop where
  natural_partition_ne_zero : partition (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u)≠0
  raw_factor : (fun y => Complex.exp (channelComplexTiltExponent prior s (x false) P y))
    =ᵐ[Channel.posterior prior s (x false)] (fun y =>
      partition (Channel.posterior prior s (x false))
        (coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u) *
          coarseTwoStartOffsetWeight cρ prior hJ s h Cstar x n q lam u y)
  partition_factor : channelComplexTiltPartition prior s (x false) P =
    partition (Channel.posterior prior s (x false))
      (coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u) *
        coarseTwoStartOffsetPartition cρ prior hJ s h Cstar x n q lam u
  raw_integrable : Integrable (fun y => Complex.exp
    (channelComplexTiltExponent prior s (x false) P y)) (Channel.posterior prior s (x false))
  raw_partition_ne_zero : channelComplexTiltPartition prior s (x false) P≠0
  density_eq : coarseTwoStartOffsetDensity cρ prior hJ s h Cstar x n q lam u
    =ᵐ[Channel.posterior prior s (x false)] channelComplexTiltDensity prior s (x false) P

/-- Generic algebraic adapter. Public chord suppliers below prove its exponent premise literally. -/
theorem coarseTwoStart_density_identification_of_exponent (P : EulerTiltParameter ι)
    (hexp : ∀ y, Complex.exp (channelComplexTiltExponent prior s (x false) P y)=
      coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u y *
        Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (h1 : (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar x n q lam u y
      ∂Channel.posterior prior s (x false))=1)
    (hi : Integrable (coarseTwoStartOffsetWeight cρ prior hJ s h Cstar x n q lam u)
      (Channel.posterior prior s (x false)))
    (hn : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar x n q lam u≠0) :
    CoarseTwoStartDensityIdentification cρ prior hJ s h Cstar x n q lam u P := by
  have hae := coarseTwoStartHullDensity_eq_natural_ae cρ prior hJ s h Cstar x n q lam u
  have hf := normalizedDensity_restoration_factors (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u)
    (fun y => Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (coarseTwoStartHullDensity cρ prior hJ s h Cstar x n q lam u) hae h1
  have hc := integrable_rawWeight_restoration (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u)
    (fun y => Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (coarseTwoStartHullDensity cρ prior hJ s h Cstar x n q lam u) hae h1 hi hn
  have he : (fun y => Complex.exp (channelComplexTiltExponent prior s (x false) P y))=
      (fun y => coarseTwoStartNaturalWeight cρ prior hJ s h Cstar x n q lam u y *
        Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y)) := funext hexp
  refine ⟨hf.1,?_,?_,?_,?_,?_⟩
  · rw [he];exact hf.2.1
  · change partition _ _ = _
    rw [he];exact hf.2.2.1
  · rw [he];exact hc.1
  · change partition _ _ ≠ 0
    rw [he];exact hc.2
  · unfold channelComplexTiltDensity
    rw [he];exact hf.2.2.2

/-- The original startup weights identify the genuine canonical spatial chord at time s.
This deliberately does not evaluate a panel's analytic extension at s. -/
theorem coarseTwoStart_startup_exponent_identity (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s (x false)
      (channelComplexRealParameter 0 (lam • (x true-x false))) y =
      (∑ i : Bool × Option (HullIndex J),
        twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) lam i *
          (channelTestedExponent prior s (x false)
            (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1
            (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ)) +
      coarseTwoStartOffsetExponent prior s h x lam (s:ℂ) y := by
  rw [coarseTwoStart_hullWeights_startup,coarseTwoStart_offset_exponent_startup]
  simp [Fintype.sum_prod_type,Fintype.sum_option,
    twoStartHullWeight,coarseHullVertex,channelTestedExponent,channelComplexTiltExponent_real,
    channelEulerTiltExponent,channelEulerExponent,channelPosteriorPairDisplacement,
    inner_sub_left,inner_smul_left,Complex.ofReal_mul]

end SqrtDiffusion.RhoStar
