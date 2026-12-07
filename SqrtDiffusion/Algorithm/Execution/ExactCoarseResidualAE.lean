import SqrtDiffusion.Algorithm.Execution.ExactCoarseResidual
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Genuine a.e. derivative and residual of the actual canonical coarse candidate

Only finitely many mesh endpoints are excluded. The positive-length startup
uses its already proved derivative and quantitative residual, not a null-set argument.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set Posterior Predictor Parameters
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs p.common.J w)
include hc hC hlo hhi hg

theorem exactCoarseTrajectory_ae_residual :
    ∀ᵐ u ∂(volume.restrict (Icc s (s+h))),
      DifferentiableAt ℝ (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w)) u ∧
      ‖deriv (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w)) u-
        Channel.posteriorMean prior u (canonicalCoarsePicard prior p.common.two_le_J s h p.common.J u (z w))‖≤
        p.epsilon h/4 := by
  let T : Set ℝ := {s,s+directCoarseStartup p.common.J h} ∪
    Set.range (directCoarseEndpoint p.common.J s h)
  have hfinite : T.Finite := ((Set.finite_singleton _).insert _).union (Set.finite_range _)
  have hae : ∀ᵐ u ∂(volume : Measure ℝ),u∉T := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hfinite.measure_zero volume
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hae] with u hnot hu
  simp only [T,mem_union,mem_insert_iff,mem_singleton_iff,mem_range,not_or,not_exists] at hnot
  have hh : 0<h := p.hF_pos.trans_le hlo
  rw [←directCoarseStartupInterval_union_panels p.common.two_le_J s hh] at hu
  rcases hu with hu | hu
  · have hs : s<u := lt_of_le_of_ne hu.1 (fun he => hnot.1.1 he.symm)
    have ht : u<s+directCoarseStartup p.common.J h := lt_of_le_of_ne hu.2 hnot.1.2
    have hr := exactCoarseTrajectory_startup_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu
    have hd := hr.1.hasDerivAt (Icc_mem_nhds hs ht)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    exact hr.2
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
    have hs : directCoarseEndpoint p.common.J s h q.castSucc<u := lt_of_le_of_ne hq.1 (hnot.2 q.castSucc)
    have ht : u<directCoarseEndpoint p.common.J s h q.succ :=
      lt_of_le_of_ne hq.2 (fun he => hnot.2 q.succ he.symm)
    have hr := exactCoarseTrajectory_panel_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg q hq
    have hd := hr.1.hasDerivAt (Icc_mem_nhds hs ht)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    exact hr.2

/-- Wherever an ordinary derivative exists, its centered bound follows from actual panel/startup witnesses. -/
theorem exactCoarseTrajectory_centered_derivative {u : ℝ} (hu : u∈Icc s (s+h))
    (d : EuclideanSpace ℝ (Fin data.d))
    (hd : HasDerivAt (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w)) d u) :
    ‖d-Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
      lebesgueLog (p.common.J-1)*coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h) := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  rw [←directCoarseStartupInterval_union_panels p.common.two_le_J s hh] at hu
  rcases hu with hu | hu
  · have hr := exactCoarseTrajectory_startup_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu
    have he := (uniqueDiffOn_Icc (show s<s+directCoarseStartup p.common.J h by
      linarith [directCoarseStartup_pos p.common.J hh]) u hu).eq_deriv _ hd.hasDerivWithinAt hr.1
    rw [he,sub_self,norm_zero]
    have hlog := lebesgueLog_nonneg (p.common.J-1)
    unfold coarseTrajectoryFieldBound
    positivity
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
    have hr := exactCoarseTrajectory_panel_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg q hq
    have he := (uniqueDiffOn_Icc (sub_pos.mp (directCoarsePanel_width_pos p.common.J s hh q)) u hq).eq_deriv
      _ hd.hasDerivWithinAt hr.1
    rw [he]
    obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
    exact coarseTrajectory_panel_centered_derivative prior p.common.two_le_J s h Cstar _ _ _ _
      z g0 g1 gs w p.common.J hg hp h3 hC heps hepsL le_rfl p.common.J
      (by have := p.common.two_le_J; omega) le_rfl q hq

theorem exactCoarseTrajectory_ae_centered_derivative :
    ∀ᵐ u ∂(volume.restrict (Icc s (s+h))),
      ‖deriv (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w)) u-
        Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
        lebesgueLog (p.common.J-1)*coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h) := by
  filter_upwards [exactCoarseTrajectory_ae_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg,
    ae_restrict_mem measurableSet_Icc] with u hu hI
  exact exactCoarseTrajectory_centered_derivative p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg
    hI _ hu.1.hasDerivAt

end SqrtDiffusion.Algorithm.Execution
