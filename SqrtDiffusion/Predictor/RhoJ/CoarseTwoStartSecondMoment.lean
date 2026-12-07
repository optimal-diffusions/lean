import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartSecondMoment
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine second moments of the actual family about its first starting center -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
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

/-- Every actual combined member has an integrable common-center second moment ≤24L. -/
theorem coarseTwoStart_common_second_moment (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    (∀ j k, Integrable (fun y =>
      Channel.posteriorFluctuation prior s (z false) y j *
      Channel.posteriorFluctuation prior s (z false) y k)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)) ∧
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (Channel.posteriorFluctuation prior s (z false))))≤24*L := by
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n i
  have hU : MemLp (Channel.posteriorFluctuation prior s (z false)) 2
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_posteriorFluctuation_posterior (prior := prior) s (z false) _ _
  refine ⟨integrable_real_coordinate_products _ hU,?_⟩
  have hY : MemLp (fun y => Real.exp s • y) 2
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_signal_posterior prior s _ _
  have hc := coarseHullVertex_signal_covariance cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hm' := coarseTwoStart_pair_mean cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i (false,none)
  change ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)-
    (∫ y, Real.exp s • y ∂Channel.posterior prior s (z false))‖≤Real.sqrt (12*L) at hm'
  rw [←Channel.posteriorMean_eq_integral] at hm'
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm' 2
  rw [Real.sq_sqrt (by have := p.tolerance_pos; positivity : 0≤12*L)] at hs
  have hb := sqrt_density_reference_secondMoment_le_covariance_add_mean_sq
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)
    hd.2.2.2.2 hd.1 (fun y => (hd.2.2.1 y).le) hd.2.1 hd.2.2.2.1
    (fun y => Real.exp s • y) (measurable_signal s) hY (Channel.posteriorMean prior s (z false))
  have he := realWeightedSecondMoment_eq_secondMomentMatrix
    (μ := Channel.posterior prior s (z false))
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)
    (Channel.posteriorFluctuation prior s (z false)) hd.1
    (Filter.Eventually.of_forall fun y => (hd.2.2.1 y).le)
  have hlaw : positiveWeightMeasure (Channel.posterior prior s (z false))
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)=
      coarseTwoStartLaw cρ prior hJ s h Cstar z n i := hd.2.2.2.2.symm
  rw [hlaw] at he
  change Real.sqrt (frobeniusSq (realWeightedSecondMoment _ _
    (Channel.posteriorFluctuation prior s (z false))))≤_ at hb
  rw [he] at hb
  change Real.sqrt (frobeniusSq (realCenteredSecondMoment
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (fun y => Real.exp s • y)))≤12*L at hc
  exact hb.trans (by linarith)

end SqrtDiffusion.RhoJ
