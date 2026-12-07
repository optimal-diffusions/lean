import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryStep

/-! # Finite-prefix closure from the actual accepted execution event

All trajectory, coefficient, displacement and KL conclusions are derived. Genuine
nominal exponential moments remain explicit in the retained event. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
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
include hg p h3 hC heps hepsL


/-- No tested-family, analytic, covariance, displacement or KL oracle is assumed. -/
theorem coarseTrajectory_prefix_induction (hm : m≤J) :
    ∀ n : ℕ, n≤m → CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L (z w) n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact coarseTrajectory_zero_family prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  | succ n ih =>
    intro hn
    let k : Fin J := ⟨n,by omega⟩
    exact coarseTrajectory_successor_family prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL k (by exact Nat.lt_of_succ_le hn) (ih (by omega))

/-- The full analytic certificate is available for P_m even before its own tests. -/
theorem coarseTrajectory_prefix_analytic (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) (coarseTrajectoryFieldBound J b L)
      (coarseHullField prior J s h Cstar (z w) (coarsePriorCoefficient prior hJ s h (z w) n) q) :=
  canonicalCoarsePicard_analytic prior hJ s h (z w) Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn) q

/-- The source covariance bound holds on each whole real panel, not just its nodes. -/
theorem coarseTrajectory_prefix_covariance (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior hJ s h n t (z w)))) ≤ 7584*L :=
  canonicalCoarsePicard_covariance prior hJ s h (z w) Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn) q ht

/-- Original slots of every completed earlier block retain their actual displacement. -/
theorem coarseTrajectory_prefix_displacement (hm : m≤J) (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s+3*h) (z w)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a))‖ ≤ coarseTrajectoryDelta J b h L Cstar :=
  coarsePotentialPoint_displacement_le prior hJ s h (z w) Cstar b d1 L p h3 hC k.val
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k.val hk.le) k rfl a

/-- Genuine equal-time and starting KL, with no additional current moment premise. -/
theorem coarseTrajectory_prefix_slot_certificates (hm : m≤J) (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    (jeffreysDiv (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)))).toReal ≤
        4*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)))).toReal ≤
        2/b+6*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ∧
    (klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)))).toReal ≤ 4/b ∧
    klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a))) ≤ ENNReal.ofReal (4/b) := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have ha := coarseTrajectoryGoodPrefix_aux_certificates prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg heps hepsL k hk a
  exact coarseTrajectory_auxiliary_kl prior s h L b d1 Cstar (z w) _ p h3 hp.2.2.1 ha.2.2.1 hp.2.2.2
    (coarseTrajectory_prefix_displacement prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a)
end SqrtDiffusion.Algorithm.Execution
