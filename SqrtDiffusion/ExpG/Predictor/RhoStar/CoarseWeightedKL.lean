import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! The actual old family retains its per-test KL, before the 2J² index sum.
This supplies weighted interpolation costs without asserting the missing Euler-tilted radial bound. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual preceding family has per-test KL 2/b at zero and 4/b thereafter. -/
theorem coarseTrajectory_prior_family_kl (hm : m≤J) (n : ℕ) (hn : n≤m) (a : HullIndex J) :
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h a)
        (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
          (coarsePriorCoefficient prior hJ s h z n) a))≤
      ENNReal.ofReal (if n=0 then 2/b else 4/b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  cases n with
  | zero =>
    have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 heps hepsL
    have hk := hp.2.2.2
    have he : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z 0) a=coarseTrajectoryEuler prior s h z :=
      hullAuxPoint_zero cρ prior s h Cstar z a
    simpa only [he,hullTestedTime,ite_true] using hk
  | succ n =>
    let k : Fin J := ⟨n,by omega⟩
    have hk := (coarseTrajectory_prefix_slot_certificates cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm k (by dsimp [k]; omega) a).2.2.2
    have he : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z (n+1)) a=
        coarsePotentialPoint cρ hJ prior s h Cstar z (k,a) := by
      rw [coarsePotentialPoint_source,←coarsePicardCoefficient_eq_potential prior hJ s h z k]
      rfl
    simpa only [he,hullTestedTime,Nat.succ_ne_zero,ite_false] using hk

/-- Weighted old-family KL keeps the actual coefficient mass, with no cardinality loss. -/
theorem coarseTrajectory_prior_weighted_kl (hm : m≤J) (n : ℕ) (hn : n≤m)
    (α : HullIndex J → ℝ) (hα : ∀ a, 0≤α a) :
    (∑ a, α a*(klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h a)
        (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
          (coarsePriorCoefficient prior hJ s h z n) a))).toReal)≤
      (if n=0 then 2/b else 4/b)*(∑ a, α a) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hrate : 0≤(if n=0 then 2/b else 4/b) := by
    split <;> have := p.b_pos <;> positivity
  calc
    _ ≤ ∑ a, α a*(if n=0 then 2/b else 4/b) := by
      apply Finset.sum_le_sum
      intro a _
      have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (coarseTrajectory_prior_family_kl cρ prior hJ s h Cstar eps L b d1 z m hg
          p h3 hC heps hepsL hm n hn a)
      rw [ENNReal.toReal_ofReal hrate] at hk
      exact mul_le_mul_of_nonneg_left hk (hα a)
    _ = _ := by rw [←Finset.sum_mul]; ring

/-- The literal actual ellipse weights preserve their total mass, not the number of vertices. -/
theorem coarseTrajectory_prior_ellipse_weighted_kl (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    (∑ a, (hullWeightsAt J s h Cstar (rhoJ cρ J) q u a).re*
      (klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h a)
          (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
            (coarsePriorCoefficient prior hJ s h z n) a))).toReal)≤
      (if n=0 then 2/b else 4/b)*(hullTotalWeight s h u).re := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨_,_,hs,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have he : (∑ a, (hullWeightsAt J s h Cstar (rhoJ cρ J) q u a).re)=(hullTotalWeight s h u).re := by
    rw [←Complex.re_sum,hs]
  simpa only [he] using coarseTrajectory_prior_weighted_kl cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
    (fun a => (hullWeightsAt J s h Cstar (rhoJ cρ J) q u a).re) hσ.re_nonneg

end SqrtDiffusion.RhoStar.ExpG

