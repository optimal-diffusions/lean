import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistory

/-! # Actual retained-history nodal covariance, at arbitrary unnormalized mass -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (m : ℕ) (A : Set H) (μ : Measure H)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
include hz h0 h1 hgs

theorem coarseTrajectoryLaw_point_event (hm : m<J) (i j : Fin J)
    {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) :
    coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A μ
      {r | (coarsePicardRawEvent m i j r).1.point ∈ B} =
    μ (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A ∩
      {w | canonicalCoarsePicard prior hJ s h m (coarseNode hJ s h i j) (z w) ∈ B}) :=
  coarsePicard_history_event prior hJ s h Cstar eps L (1/b) z g0 g1 gs μ hz h0 h1 hgs m i j
    (fun w hw => coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hw.2 hm) hB

/-- All source analytic and scalar hypotheses have been discharged before this law lift. -/
theorem coarseTrajectoryLaw_raw_covariance (hA : MeasurableSet A)
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
    (heps : 0<eps) (hepsL : eps≤L) (hm : m<J) (i j : Fin J) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A μ,
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (coarsePicardRawEvent m i j r).1.time
        (coarsePicardRawEvent m i j r).1.point)) ≤ 7584*L := by
  have hf : Measurable (fun r : CoarseEulerRecord H J ι =>
      frobeniusSq (channelCovarianceMatrix prior (coarsePicardRawEvent m i j r).1.time
        (coarsePicardRawEvent m i j r).1.point)) := by
    unfold frobeniusSq
    exact Finset.measurable_sum _ (fun a _ => Finset.measurable_sum _ (fun b _ =>
      (Tests.measurable_historyChannelCovarianceEntry prior _ _ (measurable_coarsePicardTime m i j)
        (measurable_coarsePicardPoint m i j) a b).pow_const 2))
  apply coarseTrajectoryLaw_ae prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A hz h0 h1 hgs μ hA _
    (measurableSet_le hf.sqrt measurable_const)
  intro w hw
  exact (coarseTrajectory_raw_row prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hw.2 p h3 hC heps hepsL hm i j).2
end SqrtDiffusion.Algorithm.Execution
