import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartComparison
import SqrtDiffusion.Posterior.HellingerCommonCentre

/-! # Individual old-row vertices retain their sharper original KL budget -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (n : ℕ) (hn : n≤m)
include hg p h3 hC heps hepsL hm hn

/-- Each actual old-row family member retains all original moment/geometry inputs. -/
theorem coarseHullVertex_moment_inputs (a : Option (HullIndex J)) :
    let v := coarseHullVertex prior hJ s h Cstar (z w) n a
    s≤v.1 ∧ Real.exp (v.1-s)≤2 ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior v.1 v.2))≤12*L ∧
    PosteriorExpMoment prior v.1 v.2 (1/32) (16*d1) ∧
    ‖channelPosteriorPairDisplacement prior s v.1 (z w) v.2‖≤coarseTrajectoryDelta J b h L Cstar := by
  have hf := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  cases a with
  | none =>
    refine ⟨le_rfl,by norm_num [coarseHullVertex],hf.cov_start,hf.exp_start,?_⟩
    simpa [coarseHullVertex,channelPosteriorPairDisplacement] using p.delta_nonneg
  | some a => exact ⟨hf.time_ge a,hf.scale a,hf.cov_tested a,hf.exp_tested a,hf.disp a⟩

end SqrtDiffusion.Algorithm.Execution
