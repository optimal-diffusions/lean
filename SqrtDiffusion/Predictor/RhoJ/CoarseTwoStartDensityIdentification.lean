import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Posterior.NormalizedExponentRestoration
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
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
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHullIdentification
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact raw weights, partitions, and normalized densities of the spatial chord -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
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

end SqrtDiffusion.RhoJ
