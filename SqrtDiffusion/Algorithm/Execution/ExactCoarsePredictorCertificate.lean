import SqrtDiffusion.Algorithm.Execution.ExactCoarseResidualAE
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPrepared
import SqrtDiffusion.Parameters.DirectCoarseOmegaBudget

/-! # Source residual and derivative certificate for the actual returned exact coarse candidate

The stored result is identified through its actual prepared flag derived from
G_J. All analytic and scalar inputs come from the original finite prefix and
the compatible constants-only residual calibration.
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

/-- Literal candidate evaluated from the actually returned pre-corrector record. -/
def exactCoarseReturnedCurve (u : ℝ) : EuclideanSpace ℝ (Fin data.d) :=
  coarseStoredEval p.common.two_le_J s h (z w)
    (coarseEulerRecord p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
      (1/p.common.L2) z g0 g1 gs prior w).2.1.1.cache
    (coarseEulerRecord p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
      (1/p.common.L2) z g0 g1 gs prior w).2.1.2.2.2.1 u

include hg in
theorem exactCoarseReturnedCurve_eq :
    exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w =
      fun u => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J u (z w) :=
  coarseTrajectory_returned_curve prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2 (16*p.common.d1) z g0 g1 gs w hg

include hg in
theorem exactCoarseReturned_prepared :
    (coarseEulerRecord p.common.two_le_J s h Cstar (1/p.common.L2^2) (p.tolerance h)
      (1/p.common.L2) z g0 g1 gs prior w).2.1.2.2.1=true :=
  coarseTrajectory_prepared prior p.common.two_le_J s h Cstar (1/p.common.L2^2)
    (p.tolerance h) p.common.L2 (16*p.common.d1) z g0 g1 gs w hg

include hc hC hlo hhi hg

/-- The actual finite returned candidate has both source residual and absolute polynomial derivative budgets. -/
theorem exactCoarseReturned_ae_certificate :
    ∀ᵐ u ∂(volume.restrict (Icc s (s+h))),
      DifferentiableAt ℝ (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u ∧
      ‖deriv (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u-
        Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤p.epsilon h/4 ∧
      ‖deriv (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u-
        Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
        p.common.L1^directCoarseOmegaExponent*Real.sqrt (p.tolerance h/p.common.L2) := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  filter_upwards [exactCoarseTrajectory_ae_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg,
    exactCoarseTrajectory_ae_centered_derivative p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg] with u hu hdu
  exact ⟨hu.1,hu.2,hdu.trans (p.common.directOmega_field_bound hc.1.1 (p.tolerance h))⟩

/-- The polynomial derivative bound also holds at endpoints whenever an ordinary derivative exists. -/
theorem exactCoarseReturned_centered_derivative {u : ℝ} (hu : u∈Icc s (s+h))
    (d : EuclideanSpace ℝ (Fin data.d))
    (hd : HasDerivAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) d u) :
    ‖d-Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
      p.common.L1^directCoarseOmegaExponent*Real.sqrt (p.tolerance h/p.common.L2) := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg] at hd
  exact (exactCoarseTrajectory_centered_derivative p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu d hd).trans
    (p.common.directOmega_field_bound hc.1.1 (p.tolerance h))

/-- The actual closed-panel derivative value has both budgets, including both endpoints. -/
theorem exactCoarseReturned_panel_certificate (q : Fin p.common.J) {u : ℝ}
    (hu : u∈directCoarsePanel p.common.J s h q) :
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u)
      (directCoarsePanel p.common.J s h q) u ∧
    ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
      Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤p.epsilon h/4 ∧
    ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
      Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤
      p.common.L1^directCoarseOmegaExponent*Real.sqrt (p.tolerance h/p.common.L2) := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  obtain ⟨hd,hr⟩ := exactCoarseTrajectory_panel_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg q hu
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  refine ⟨hd,hr,?_⟩
  exact (coarseTrajectory_panel_centered_derivative prior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs w p.common.J hg hp h3 hC heps hepsL le_rfl p.common.J
    (by have := p.common.two_le_J; omega) le_rfl q hu).trans
    (p.common.directOmega_field_bound hc.1.1 (p.tolerance h))

/-- The positive-length startup is controlled pointwise on its closed interval. -/
theorem exactCoarseReturned_startup_certificate {u : ℝ}
    (hu : u∈directCoarseStartupInterval p.common.J s h) :
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (Real.exp (u-s) • Channel.posteriorMean prior s (z w))
      (directCoarseStartupInterval p.common.J s h) u ∧
    ‖Real.exp (u-s) • Channel.posteriorMean prior s (z w)-
      Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤p.epsilon h/4 := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  exact exactCoarseTrajectory_startup_residual p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu

omit hc hC hhi in
/-- Both genuine one-sided derivatives at the startup join, without assuming an ordinary derivative. -/
theorem exactCoarseReturned_startup_join :
    let t := s+directCoarseStartup p.common.J h
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (Real.exp (t-s) • Channel.posteriorMean prior s (z w)) (Iic t) t ∧
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (Channel.posteriorMean prior t (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w t)) (Ici t) t := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  simpa only [Nat.sub_add_cancel (show 1≤p.common.J by have := p.common.two_le_J; omega)] using
    canonicalCoarsePicard_startup_join prior p.common.two_le_J s h (z w)
      (p.hF_pos.trans_le hlo) (p.common.J-1)

omit hc hC hhi in
/-- Right derivative at each panel's left endpoint, without an ordinary differentiability premise. -/
theorem exactCoarseReturned_right_derivative (q : Fin p.common.J) :
    let t := directCoarseEndpoint p.common.J s h q.castSucc
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q t) (Ici t) t := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  exact hasDerivWithinAt_canonicalCoarsePicard_right prior p.common.two_le_J s h (z w)
    (p.hF_pos.trans_le hlo) p.common.J (by have := p.common.two_le_J; omega) q

omit hc hC hhi in
/-- Left derivative at each panel's right endpoint, without an ordinary differentiability premise. -/
theorem exactCoarseReturned_left_derivative (q : Fin p.common.J) :
    let t := directCoarseEndpoint p.common.J s h q.succ
    HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
      (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q t) (Iic t) t := by
  rw [exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg]
  exact hasDerivWithinAt_canonicalCoarsePicard_left prior p.common.two_le_J s h (z w)
    (p.hF_pos.trans_le hlo) p.common.J (by have := p.common.two_le_J; omega) q

end SqrtDiffusion.Algorithm.Execution
