import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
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
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual complex spatial-chord likelihood and dimension-free covariance -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- The raw full chord exponential, its partition, and its normalized density are identified
under only the original two endpoint good histories and the inherited source scale. -/
theorem coarseTwoStart_chord_identification
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) (hp : MemLp id 2 prior) :
    CoarseTwoStartDensityIdentification cρ prior hJ s h Cstar z n q lam u
      (coarseTwoStartChordParameter prior hJ s h z n q lam u) := by
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have he := coarseTwoStart_exponent_identity cρ prior hJ s h Cstar z n q lam u
    p.step_pos (lt_of_lt_of_le (by norm_num) hC) hς
  have h1 := (coarseTwoStartHull_density_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  have hi := (coarseTwoStart_offset_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).1
  have hz := (coarseTwoStart_offset_normalized cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).1
  refine coarseTwoStart_density_identification_of_exponent cρ prior hJ s h Cstar z n q lam u
    (coarseTwoStartChordParameter prior hJ s h z n q lam u) ?_ h1 hi hz
  intro y
  rw [he y,Complex.exp_add]
  rfl

/-- Genuine normalized moments and covariance belong to the actual chord likelihood. -/
theorem coarseTwoStart_chord_covariance
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z false))
      (channelComplexTiltDensity prior s (z false)
        (coarseTwoStartChordParameter prior hJ s h z n q lam u))
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hid := coarseTwoStart_chord_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hc := coarseTwoStart_offset_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  exact hc.congr_ae _ (measurable_channelComplexTiltDensity prior s _ _) hid.density_eq

/-- Separate startup identifies the genuine canonical chord, retaining the raw natural partition. -/
theorem coarseTwoStart_chord_startup_identification :
    CoarseTwoStartDensityIdentification cρ prior hJ s h Cstar z n q lam (s:ℂ)
      (channelComplexRealParameter 0 (lam • (z true-z false))) := by
  have hs := coarseTwoStart_offset_startup cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have h1 : (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y
      ∂Channel.posterior prior s (z false))=1 := by
    rw [←hs.2.2.2];exact hs.2.2.1
  have hi : Integrable (coarseTwoStartOffsetWeight cρ prior hJ s h Cstar z n q lam (s:ℂ))
      (Channel.posterior prior s (z false)) := by
    rw [coarseTwoStart_offset_weight_startup,←hs.2.2.2]
    exact hs.2.1
  have hz : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)≠0 := by
    rw [hs.1];exact one_ne_zero
  refine coarseTwoStart_density_identification_of_exponent cρ prior hJ s h Cstar z n q lam (s:ℂ)
    (channelComplexRealParameter 0 (lam • (z true-z false))) ?_ h1 hi hz
  intro y
  rw [coarseTwoStart_startup_exponent_identity cρ prior hJ s h Cstar z n q lam y,Complex.exp_add]
  rfl

include q in
/-- Startup covariance is proved separately, without an ellipse-at-start hypothesis. -/
theorem coarseTwoStart_chord_startup_covariance (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z false))
      (channelComplexTiltDensity prior s (z false)
        (channelComplexRealParameter 0 (lam • (z true-z false))))
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hid := coarseTwoStart_chord_startup_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hc := coarseTwoStart_offset_startup_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  exact hc.congr_ae _ (measurable_channelComplexTiltDensity prior s _ _) hid.density_eq

end SqrtDiffusion.RhoStar
