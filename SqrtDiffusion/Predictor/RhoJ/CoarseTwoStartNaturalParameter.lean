import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordPoint
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Posterior.CommonReferenceExponent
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact natural parameters and Euler terms of the actual two-start chord -/
noncomputable section
open MeasureTheory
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

/-- The actual finite family in literal first-start natural coordinates. -/
def coarseTwoStartNaturalParameter (i : Bool × Option (HullIndex J)) : EuclideanSpace ℂ ι × ℂ :=
  (Complex.exp (((coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1-s:ℝ):ℂ) •
    realEuclideanComplexification (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2,
    Complex.exp (((coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1-s:ℝ):ℂ)^2)

/-- No moment estimate is used: both natural-parameter coordinates agree pointwise. -/
theorem coarseTwoStart_natural_parameter (hh : 0<h) (hC : 0<Cstar)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    (∑ i, twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i •
      coarseTwoStartNaturalParameter cρ prior hJ s h Cstar x n i) +
      ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (coarseTwoStartResidual prior s x lam),0) : EuclideanSpace ℂ ι × ℂ) =
      (Complex.exp (u-(s:ℂ)) • coarseTwoStartChordPoint prior hJ s h x n q lam u,
        Complex.exp (u-(s:ℂ))^2) := by
  have hside (j : Bool) :
      (1-∑ a, hullWeightsAt J s h Cstar (rhoJ cρ J) q u a) •
        coarseTwoStartNaturalParameter cρ prior hJ s h Cstar x n (j,none) +
      (∑ a, hullWeightsAt J s h Cstar (rhoJ cρ J) q u a •
        coarseTwoStartNaturalParameter cρ prior hJ s h Cstar x n (j,some a)) +
      ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x j-Channel.posteriorMean prior s (x j)),0) : EuclideanSpace ℂ ι × ℂ) =
      (Complex.exp (u-(s:ℂ)) • coarsePicardComplexPoint prior hJ s h (x j) n q u,
        Complex.exp (u-(s:ℂ))^2) := by
    simpa only [coarseTwoStartNaturalParameter,coarseHullVertex,sub_self,
      Complex.ofReal_zero,Complex.exp_zero,one_smul,one_pow,
      show s+3*h-s=3*h by ring,coarsePicardComplexPoint] using
      hullComplexPoint_natural_parameter prior (by omega : J≠0) s hh hC
        (rhoJ_pos cρ J) (x j) (coarsePriorCoefficient prior hJ s h (x j) n) q u hς
  rw [twoStartHullWeight_sum_smul]
  have hres : ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
      (coarseTwoStartResidual prior s x lam),0) : EuclideanSpace ℂ ι × ℂ) =
      (1-(lam:ℂ)) • (Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x false-Channel.posteriorMean prior s (x false)),0) +
      (lam:ℂ) • (Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x true-Channel.posteriorMean prior s (x true)),0) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.smul_fst,coarseTwoStartResidual,map_add,map_smul]
      simp only [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.coe_smul]
      module
    · simp
  rw [hres]
  rw [show ∀ A B C D : EuclideanSpace ℂ ι × ℂ,
    (1-(lam:ℂ)) • A+(lam:ℂ) • B+((1-(lam:ℂ)) • C+(lam:ℂ) • D)=
      (1-(lam:ℂ)) • (A+C)+(lam:ℂ) • (B+D) by intros;module]
  rw [hside false,hside true]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,coarseTwoStartChordPoint]
    module
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

/-- The full common-reference exponent, including every Euler term, is exactly the actual chord exponent. -/
theorem coarseTwoStart_exponent_identity (hh : 0<h) (hC : 0<Cstar)
    (hς : Predictor.hullTotalWeight s h u≠0) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s (x false)
      (coarseTwoStartChordParameter prior hJ s h x n q lam u) y =
      (∑ i : Bool × Option (HullIndex J),
        twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) lam i *
          (channelTestedExponent prior s (x false)
            (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).1
            (coarseHullVertex cρ prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ)) +
      coarseTwoStartOffsetExponent prior s h x lam u y := by
  have hp := coarseTwoStart_natural_parameter cρ prior hJ s h Cstar x n q lam u hh hC hς
  have hv := congrArg Prod.fst hp
  have hQ := congrArg Prod.snd hp
  simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst] at hv
  simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,add_zero] at hQ
  rw [coarseTwoStartChordParameter,channelComplexTiltExponent_eq_commonReference]
  rw [←hv,←hQ,commonReferenceNaturalExponent_sum _ _ _ (sum_twoStartHullWeight _ _)]
  rw [complexBilinearRealDot_smul,complexBilinearRealDot_complexification]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [channelTestedExponent_eq_commonReference]
  rfl

end SqrtDiffusion.RhoJ
