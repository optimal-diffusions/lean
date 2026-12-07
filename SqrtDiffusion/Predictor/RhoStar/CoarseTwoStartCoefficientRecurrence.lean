import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCoefficientGeometry
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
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
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! Actual centered-field differences yield a finite weighted DCT-I coefficient recurrence.
The successor is a mathematical coefficient row, not an additional executed row. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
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
variable (n : ℕ) (hn : n≤m) (q : Fin J)
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn

/-- The centered-field correction includes the separately proved genuine starting-mean secant. -/
theorem coarseTwoStart_centered_field_difference (hp : MemLp id 2 prior) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseHullField cρ prior J s h Cstar (z true)
        (coarsePriorCoefficient prior hJ s h (z true) n) q u-
      coarseHullField cρ prior J s h Cstar (z false)
        (coarsePriorCoefficient prior hJ s h (z false) n) q u‖ ≤
      768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n)) := by
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hs := coarseTwoStart_separate_continuation_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp
  have hstart := coarseTwoStart_starting_mean_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have hpoint := coarsePicardComplexPoint_difference_le cρ prior hJ s p.step_pos h3
    (z false) (z true) n q hu
  have hv := coarseHull_scale_le_two cρ J s h q p.step_pos h3 hu
  have hv2 : ‖Complex.exp (u-(s:ℂ))‖^2 ≤ 4 := by nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))]
  have hgap := coarseCoefficientGap_nonneg cρ (coarsePriorCoefficient prior hJ s h (z false) n)
    (coarsePriorCoefficient prior hJ s h (z true) n)
  have he : coarseHullField cρ prior J s h Cstar (z true)
        (coarsePriorCoefficient prior hJ s h (z true) n) q u-
      coarseHullField cρ prior J s h Cstar (z false)
        (coarsePriorCoefficient prior hJ s h (z false) n) q u =
      (coarseHullMean cρ prior J s h Cstar (z true)
        (coarsePriorCoefficient prior hJ s h (z true) n) q u-
      coarseHullMean cρ prior J s h Cstar (z false)
        (coarsePriorCoefficient prior hJ s h (z false) n) q u)-
      Complex.exp (u-(s:ℂ)) • realEuclideanComplexification
        (Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)) := by
    simp only [coarseHullField,coarseHullMean,map_sub]
    module
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,realEuclideanComplexification.norm_map]
  have hpoint' := hpoint.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hstart (by positivity : 0≤3*h))) le_rfl)
  calc
    _ ≤ 768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z true) n q u-
          coarsePicardComplexPoint prior hJ s h (z false) n q u‖+
        ‖Complex.exp (u-(s:ℂ))‖*(768*L*‖z true-z false‖) :=
      add_le_add hs (mul_le_mul_of_nonneg_left hstart (norm_nonneg _))
    _ ≤ 768*L*4*(‖z true-z false‖+3*h*(768*L*‖z true-z false‖)+
        h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n))+
        2*(768*L*‖z true-z false‖) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity)) hpoint'
          (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

/-- The actual difference is analytic on a common open neighborhood of the original ellipse. -/
theorem coarseTwoStart_centered_field_difference_analytic (hp : MemLp id 2 prior) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)
      (768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n)))
      (fun u => coarseHullField cρ prior J s h Cstar (z true)
        (coarsePriorCoefficient prior hJ s h (z true) n) q u-
      coarseHullField cρ prior J s h Cstar (z false)
        (coarsePriorCoefficient prior hJ s h (z false) n) q u) := by
  obtain ⟨U0,hU0,hd0,hsub0,_⟩ := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1 (z false) m (hg false) p h3 hC heps hepsL hm n hn q
  obtain ⟨U1,hU1,hd1,hsub1,_⟩ := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1 (z true) m (hg true) p h3 hC heps hepsL hm n hn q
  apply AnalyticOnBernsteinEllipse.of_filled_bound (rhoJ_ge_one cρ J)
    (hU1.inter hU0) ((hd1.mono inter_subset_left).sub (hd0.mono inter_subset_right))
    (fun u hu => ⟨hsub1 hu,hsub0 hu⟩)
  intro u hu
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
  exact coarseTwoStart_centered_field_difference cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp hu


/-- Every actual successor DCT-I mode satisfies the source-weighted difference recurrence.
At n=m=J this is only the mathematical coefficient array, not an executed extra row. -/
theorem coarseTwoStart_coefficient_difference (hp : MemLp id 2 prior) (r : Fin J) :
    (rhoJ cρ J)^r.val *
      ‖coarsePriorCoefficient prior hJ s h (z true) (n+1) q r-
        coarsePriorCoefficient prior hJ s h (z false) (n+1) q r‖ ≤
      54*(768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n))) := by
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)
  let d (i : Bool) := coarsePriorCoefficient prior hJ s h (z i) n
  let f (i : Bool) := coarseHullField cρ prior (N+1) s h Cstar (z i) (d i) q
  let v (i : Bool) := directCoarseSamples hJ s h (Channel.posteriorMean prior s (z i))
    (Channel.posteriorMean prior) (coarseHullCurve prior (N+1) s h (z i) (d i) q)
  have hd (i : Bool) : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (f i) =
      fun j => realEuclideanComplexification (v i q j) := by
    funext j
    unfold lobattoNodalData f v directCoarseSamples
    apply coarseHullField_real cρ prior (N+1) s h (z i) (d i) q Cstar (by omega)
      p.step_pos (by linarith)
    apply hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
      (rhoJ_ge_one cρ (N+1)) (rhoJ_le_21_20 cρ (N+1)) q
    exact ofReal_mem_panelEllipse hab (rhoJ_ge_one cρ (N+1)) (lobattoNode_mem hJ _ _ hab.le j)
  have hdiff : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (fun u => f true u-f false u) =
      fun j => realEuclideanComplexification (v true q j-v false q j) := by
    funext j
    have h1 := congrFun (hd true) j
    have h0 := congrFun (hd false) j
    simpa only [lobattoNodalData,map_sub] using congrArg₂ (fun a b => a-b) h1 h0
  have hf := coarseTwoStart_centered_field_difference_analytic cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have hb := rhoJ_coeff_54 cρ hN hab hf r
  change (rhoJ cρ (N+1))^r.val * ‖lobattoChebyshevCoefficient N
    (lobattoNodalData hN _ _ (fun u => f true u-f false u)) r‖ ≤ _ at hb
  rw [hdiff] at hb
  have hmap := map_lobattoChebyshevCoefficient realEuclideanComplexification.toLinearMap
    (fun j => v true q j-v false q j) r
  simp only [LinearIsometry.coe_toLinearMap] at hmap
  rw [←hmap,realEuclideanComplexification.norm_map] at hb
  have hsub : lobattoChebyshevCoefficient N (fun j => v true q j-v false q j) r =
      lobattoChebyshevCoefficient N (v true q) r-lobattoChebyshevCoefficient N (v false q) r := by
    simp only [lobattoChebyshevCoefficient,smul_sub,Finset.sum_sub_distrib]
  rw [hsub] at hb
  change (rhoJ cρ (N+1))^r.val * ‖coarsePicardCoefficient prior hJ s h (z true) n q r-
    coarsePicardCoefficient prior hJ s h (z false) n q r‖ ≤ _
  rw [coarsePicardCoefficient_eq_hull_samples prior hJ s h (z true) p.step_pos n q r,
    coarsePicardCoefficient_eq_hull_samples prior hJ s h (z false) p.step_pos n q r]
  simp only [coarseCoefficient,Fin.cast_eq_self]
  convert hb using 1
  rfl

/-- A genuine finite weighted recurrence for the mathematical prior-row arrays.
No contraction or additional executed/certified row is asserted. -/
theorem coarseTwoStart_coefficient_gap_recurrence (hp : MemLp id 2 prior) :
    coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) (n+1))
      (coarsePriorCoefficient prior hJ s h (z true) (n+1)) ≤
      (J:ℝ)^2*(54*(768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n)))) := by
  unfold coarseCoefficientGap at ⊢
  calc
    _ ≤ ∑ q : Fin J, ∑ r : Fin J,
        54*(768*L*((6+9216*h*L)*‖z true-z false‖+
          4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
            (coarsePriorCoefficient prior hJ s h (z true) n))) := by
      apply Finset.sum_le_sum; intro q _
      apply Finset.sum_le_sum; intro r _
      exact coarseTwoStart_coefficient_difference cρ prior hJ s h Cstar eps L b d1 z m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp r
    _ = _ := by simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,coarseCoefficientGap]; ring

end SqrtDiffusion.RhoStar
