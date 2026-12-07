import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectoryAddress
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullLikelihoodBound

/-! # Actual coarse finite-prefix analytic closure

The only event assumptions are actual earlier accepted/joint-good records and
genuine nominal exponential moments. All analytic, covariance, displacement and
KL conclusions are derived. P_J is a mathematical output, not an extra score row. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators Classical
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



/-- A genuine open nonzero-partition neighborhood carries all actual continuations. -/
theorem coarseTrajectory_prefix_open_continuation (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) :
    let d := coarsePriorCoefficient prior hJ s h (z w) n
    let U := coarseHullAnalyticOpen prior J s h Cstar (z w) d q
    IsOpen U ∧ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) ⊆ U ∧
    DifferentiableOn ℂ (coarseHullMean prior J s h Cstar (z w) d q) U ∧
    (∀ i j, DifferentiableOn ℂ (fun u => coarseHullCovariance prior J s h Cstar (z w) d q u i j) U) ∧
    (∀ y, DifferentiableOn ℂ (fun u => coarseHullDensity prior J s h Cstar (z w) d q u y) U) := by
  have hi := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  exact ⟨isOpen_coarseHullAnalyticOpen prior J s h Cstar (z w) _ q hi.exp_start,
    panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar (z w) _ q (by omega) p.step_pos h3 hC hi p.tilt_guard,
    differentiableOn_coarseHullMean prior J s h Cstar (z w) _ q hi.exp_start,
    differentiableOn_coarseHullCovariance prior J s h Cstar (z w) _ q hi.exp_start,
    differentiableOn_coarseHullDensity prior J s h Cstar (z w) _ q hi.exp_start⟩

/-- The actual normalized likelihood, including its integrability, has the calibrated L2 bound. -/
theorem coarseTrajectory_prefix_likelihood (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    let H := coarseHullDensity prior J s h Cstar (z w) (coarsePriorCoefficient prior hJ s h (z w) n) q u
    MemLp (fun y => H y-1) 2 (Channel.posterior prior s (z w)) ∧
    (∫ y, ‖H y-1‖^2 ∂Channel.posterior prior s (z w)) ≤
      64*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have hi := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  have hb := coarseHullDensity_l2 prior J s h Cstar (z w) _ q (by omega) p.step_pos h3 hC hi
    p.tilt_guard p.epsilon_sq_guard hu
  exact ⟨hb.1,hb.2.1.trans hb.2.2⟩

/-- Direct source input for the separate starting-point Frobenius supplier. -/
theorem coarseTrajectory_prefix_covariance_clm (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    clmFrobeniusSq (Channel.posteriorCovariance prior t
      (canonicalCoarsePicard prior hJ s h n t (z w))) ≤ (7584*L)^2 :=
  canonicalCoarsePicard_covariance_clm prior hJ s h (z w) Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn) q ht

/-- Endpoint modes and repeated numerical coefficients retain their original indices. -/
theorem coarseTrajectory_prefix_coefficients (hm : m≤J) (n : ℕ) (hn : n≤m) (q r : Fin J) :
    (26/25:ℝ)^r.val*‖coarsePicardCoefficient prior hJ s h (z w) n q r‖ ≤
      54*coarseTrajectoryFieldBound J b L :=
  coarsePicardCoefficient_bound prior hJ s h (z w) Cstar b d1 L p h3 hC n
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn) q r
end SqrtDiffusion.Algorithm.Execution
