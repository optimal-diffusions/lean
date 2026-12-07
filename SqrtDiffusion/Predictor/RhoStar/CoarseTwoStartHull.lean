import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Posterior.TwoPointSectorPartition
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine combined complex normalization before the common Euler-offset tilt -/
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

def coarseTwoStartHullPartition (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : ℂ :=
  twoPointPartition (Channel.posterior prior s (x false))
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
    (coarseTwoStartDensity cρ prior hJ s h Cstar x n)

def coarseTwoStartHullDensity (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : EuclideanSpace ℝ ι → ℂ :=
  twoPointNormalizedDensity (Channel.posterior prior s (x false))
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
    (coarseTwoStartDensity cρ prior hJ s h Cstar x n)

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
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStartHull_partition_control :
    ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1‖≤
        12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) ∧
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b))≤1/2 ∧
      1/2≤‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u‖ := by
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hb := norm_twoPointPartition_sub_one_le_twelve_sqrt_card_mul
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2) (false,none) (25/b)
    (fun i => coarseTwoStart_pair_hellinger cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1) (fun i => (hw i).2)
  have hb' : ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1‖≤
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) := by
    simpa only [coarseTwoStartHullPartition,card_coarseTwoStartFamily,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hb
  have hs := p.two_start_hull_normalization_budget
  refine ⟨hb',hs,?_⟩
  have ht := norm_sub_le
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u)
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u-1)
  simp only [sub_sub_cancel,norm_one] at ht
  linarith

theorem coarseTwoStartHull_density_control :
    coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u≠0 ∧
      Integrable (coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u)
        (Channel.posterior prior s (z false)) ∧
      (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y
        ∂Channel.posterior prior s (z false))=1 ∧
      (∀ y, ‖coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y‖≤
        2*∑ i, (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i).re*
          coarseTwoStartDensity cρ prior hJ s h Cstar z n i y) ∧
      (∫ y, ‖coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam u y‖
        ∂Channel.posterior prior s (z false))≤2 := by
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hsum := sum_twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam
  have hZ := (coarseTwoStartHull_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2
  have hnz : coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam u≠0 := by
    intro hz; rw [hz,norm_zero] at hZ; norm_num at hZ
  exact ⟨hnz,integrable_twoPointNormalizedDensity _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1),
    integral_twoPointNormalizedDensity_eq_one _ _ hnz,
    twoPointNormalizedDensity_norm_domination _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).2.2.1) hZ,
    integral_norm_twoPointNormalizedDensity_le_two _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
      (fun i => (hd i).2.2.2.1) hZ⟩

end SqrtDiffusion.RhoStar
