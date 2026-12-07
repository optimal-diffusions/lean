import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.Posterior.AbsoluteTiltCovarianceFloor

/-! # Post-tilt common-center covariance of the actual restored family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- A reusable actual-family adapter. Ellipse and startup callers derive these three inputs. -/
theorem coarseTwoStart_offset_common_covariance_of_absolute (hp : MemLp id 2 prior)
    (hd : AbsoluteHullDomination (Channel.posterior prior s (z (w false))) Finset.univ
      (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n)
      (fun i => (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i).re) 2
      (coarseTwoStartHullDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u))
    (h1 : (∫ y, coarseTwoStartHullDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y
      ∂Channel.posterior prior s (z (w false)))=1)
    (hc : ‖hullEulerOffset s h u‖≤34*h^2) :
    Measurable (coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u) ∧
    Integrable (fun y => ‖coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y‖)
      (Channel.posterior prior s (z (w false))) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y‖
      ∂Channel.posterior prior s (z (w false)))≤5 ∧
    (∀ i j, Integrable (fun y =>
      ‖coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y‖ *
      (Channel.posteriorFluctuation prior s (z (w false)) y i *
      Channel.posteriorFluctuation prior s (z (w false)) y j))
      (Channel.posterior prior s (z (w false)))) ∧
    complexFrobeniusNorm (complexCenteredSecondMoment
      (Channel.posterior prior s (z (w false)))
      (coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u)
      (Channel.posteriorFluctuation prior s (z (w false))))≤768*L := by
  have ht := coarseTwoStart_offset_tiltedMoments prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hguards := coarseTwoStart_offset_norm_guards p hc
  have hs : 16*2*(‖hullEulerOffset s h u‖*coarseTwoStartOffsetBudget J d1/(1/160))≤1/2 := by
    simpa only [show (16:ℝ)*2=32 by norm_num] using hguards.2
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z (w false))
  have hUΘ : ∀ y, ‖Channel.posteriorFluctuation prior s (z (w false)) y‖^2≤
      coarseTwoStartStatistic prior s (fun j => z (w j)) lam y := by
    intro y
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hsec : ∀ i ∈ (Finset.univ : Finset (Bool × Option (HullIndex J))), ∀ j k,
      Integrable (fun y => Channel.posteriorFluctuation prior s (z (w false)) y j *
        Channel.posteriorFluctuation prior s (z (w false)) y k)
      (positiveWeightMeasure (Channel.posterior prior s (z (w false)))
        (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n i)) := by
    intro i _
    change ∀ j k, Integrable _ (positiveDensityLaw _ _)
    rw [←(coarseTwoStartDensity_control prior hJ s h Cstar (fun j => z (w j)) n i).2.2.2.2]
    exact (coarseTwoStart_common_second_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i).1
  have hmoment : ∀ i ∈ (Finset.univ : Finset (Bool × Option (HullIndex J))),
      Real.sqrt (frobeniusSq (secondMomentMatrix
        (μ := positiveWeightMeasure (Channel.posterior prior s (z (w false)))
          (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n i))
        (Channel.posteriorFluctuation prior s (z (w false)))))≤24*L := by
    intro i _
    change Real.sqrt (frobeniusSq (secondMomentMatrix (μ := positiveDensityLaw _ _) _))≤_
    rw [←(coarseTwoStartDensity_control prior hJ s h Cstar (fun j => z (w j)) n i).2.2.2.2]
    exact (coarseTwoStart_common_second_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i).2
  have hi := absolute_tilted_covariance hd ht hguards.1 hs h1
    (Channel.posteriorFluctuation prior s (z (w false))) hUm hUΘ
    (by positivity [p.tolerance_pos] : 0≤24*L) hsec hmoment 0
  have hf := p.two_start_covariance_floor
  have hlog : 64*‖hullEulerOffset s h u‖*(coarseTwoStartOffsetBudget J d1 +
      Real.log (8*2/((1/160)*(1/b^2))))≤1/160 := by
    rw [p.two_start_covariance_log_identity]
    exact p.two_start_covariance_norm_guard hc
  have hcov := absolute_tilted_covariance_explicit_floor hd ht hf.1 hf.2.1 hf.2.2
    (by norm_num : (1/160:ℝ)≤1) hlog hs h1
    (Channel.posteriorFluctuation prior s (z (w false))) hUm hUΘ hsec hmoment
  refine ⟨absolute_measurable_tilted_normalizedDensity hd ht,hi.1,?_,hi.2.2.1,?_⟩
  · exact hi.2.1.trans (by norm_num)
  · change complexFrobeniusNorm (complexCenteredSecondMoment _ _ _)≤_ at hcov ⊢
    exact hcov.trans (by nlinarith [p.tolerance_pos])

end SqrtDiffusion.Algorithm.Execution
