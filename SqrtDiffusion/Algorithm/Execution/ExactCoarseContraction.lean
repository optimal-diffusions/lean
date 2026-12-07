import SqrtDiffusion.Algorithm.Execution.CoarseFiniteContraction
import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectory

/-! # Source-quarter contraction under the literal exact schedule

Every scalar premise is derived from the original calibration and interval
range. Only the original finite actual prefix is retained. These bounds do
not assert residual accuracy, virtual completeness or extra executed rows.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC) (w : H) (m : ℕ)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w)
include hcal hC hlo hhi hg

/-- Every certified input row contracts the next mathematical difference by source1/4. -/
theorem exactCoarseTrajectory_prefix_contraction (hm : m≤p.common.J) (k : ℕ) (hk : k≤m)
    (q : Fin p.common.J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint p.common.J s h q.castSucc)
      (directCoarseEndpoint p.common.J s h q.succ) (26/25)) :
    ‖coarsePicardComplexPoint prior p.common.two_le_J s h (z w) (k+1) q u-
      coarsePicardComplexPoint prior p.common.two_le_J s h (z w) k q u‖≤
      (1/4:ℝ)^k*coarseContractionFirstBound (J := p.common.J) h p.common.L2 (p.tolerance h) := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_prefix_contraction prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m
    hg hp h3 hC heps hepsL hm k hk q u hu

/-- An execution-facing version explicitly restricts the returned next row to J. -/
theorem exactCoarseTrajectory_executed_contraction (hm : m≤p.common.J)
    (k : Fin p.common.J) (hk : k.val≤m) (q : Fin p.common.J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint p.common.J s h q.castSucc)
      (directCoarseEndpoint p.common.J s h q.succ) (26/25)) :
    k.val+1≤p.common.J ∧
    ‖coarsePicardComplexPoint prior p.common.two_le_J s h (z w) (k.val+1) q u-
      coarsePicardComplexPoint prior p.common.two_le_J s h (z w) k.val q u‖≤
      (1/4:ℝ)^k.val*coarseContractionFirstBound (J := p.common.J) h p.common.L2 (p.tolerance h) :=
  ⟨by have := k.isLt; omega,
    exactCoarseTrajectory_prefix_contraction p Cstar prior s h z g0 g1 gs hcal hC hlo hhi w m hg hm k.val hk q hu⟩

/-- Real canonical rows inherit the same finite geometric bound, including panel endpoints. -/
theorem exactCoarseTrajectory_prefix_contraction_real (hm : m≤p.common.J) (k : ℕ) (hk : k≤m)
    (q : Fin p.common.J) {t : ℝ} (ht : t∈directCoarsePanel p.common.J s h q) :
    ‖canonicalCoarsePicard prior p.common.two_le_J s h (k+1) t (z w)-
      canonicalCoarsePicard prior p.common.two_le_J s h k t (z w)‖≤
      (1/4:ℝ)^k*coarseContractionFirstBound (J := p.common.J) h p.common.L2 (p.tolerance h) := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_prefix_contraction_real prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m
    hg hp h3 hC heps hepsL hm k hk q ht

end SqrtDiffusion.Algorithm.Execution
