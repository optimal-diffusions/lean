import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistoryBounds

/-! # Constants-before-data exact-source trajectory closure

The complete scalar budget is derived from the calibrated schedule. Genuine
nominal moments remain in the literal actual accepted-prefix event. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters Predictor
variable {c : Constants} {data : ProblemData}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable {H : Type*}
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))

abbrev ExactCoarseTrajectoryGoodPrefix (m : ℕ) (w : H) : Prop :=
  CoarseTrajectoryGoodPrefix prior s h (1/p.common.L2^2) (p.tolerance h) (16*p.common.d1) (z w) m
    (coarseEulerRecord p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h) (1/p.common.L2) z g0 g1 gs prior w)

variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)
include hcal hC hlo hhi

omit prior s z g0 g1 gs in
theorem exactCoarseTrajectory_source_guards :
    CoarseTrajectoryScale p.common.J p.common.L2 p.common.d1 h (p.tolerance h) Cstar ∧
    3*h≤Real.log 2 ∧ 0<1/p.common.L2^2 ∧ 1/p.common.L2^2≤p.tolerance h :=
  ⟨p.coarseTrajectory_scale (by linarith) hcal hlo hhi,
    p.prefix_three_h_le_log_two hcal.1.1 hhi,
    one_div_pos.mpr (pow_pos p.common.L2_pos 2), p.coarseTrajectory_tolerance_lower hlo hhi⟩

variable (m : ℕ) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w)
include hg

/-- Every prior-family premise needed by the analytic hull is proved by the actual execution induction. -/
theorem exactCoarseTrajectory_induction (hm : m≤p.common.J) :
    ∀ n : ℕ, n≤m → CoarseTrajectoryPriorFamily prior p.common.two_le_J s h Cstar
      p.common.L2 p.common.d1 (p.tolerance h) (z w) n := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_prefix_induction prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
    hp h3 hC heps hepsL hm

theorem exactCoarseTrajectory_covariance (hm : m≤p.common.J) (n : ℕ) (hn : n≤m)
    (q : Fin p.common.J) {t : ℝ} (ht : t∈directCoarsePanel p.common.J s h q) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior p.common.two_le_J s h n t (z w)))) ≤ 7584*p.tolerance h := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_prefix_covariance prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
    hp h3 hC heps hepsL hm n hn q ht

theorem exactCoarseTrajectory_original_slot_kl_sum (hm : m≤p.common.J) :
    klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w))) +
      (∑ k : Fin m, ∑ a : HullIndex p.common.J,
        klDiv (Channel.posterior prior s (z w))
          (Channel.posterior prior (s+3*h)
            (coarsePotentialPoint p.common.two_le_J prior s h Cstar (z w) (⟨k.val,k.isLt.trans_le hm⟩,a)))) ≤
      ENNReal.ofReal ((2+8*(m:ℝ)*(p.common.J:ℝ)^2)/p.common.L2) := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_prefix_kl_sum prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
    hp h3 hC heps hepsL hm

theorem exactCoarseTrajectory_raw_covariance (hm : m<p.common.J) (i j : Fin p.common.J) :
    let r := coarseEulerRecord p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
      (1/p.common.L2) z g0 g1 gs prior w
    r.2.2[2+2*p.common.J+m*coarseRoundAllowance p.common.J+i.val*p.common.J+j.val]? =
      some (coarsePicardRawEvent m i j r) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (coarsePicardRawEvent m i j r).1.time
      (coarsePicardRawEvent m i j r).1.point)) ≤ 7584*p.tolerance h := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseTrajectory_raw_row prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m hg
    hp h3 hC heps hepsL hm i j
end SqrtDiffusion.Algorithm.Execution
