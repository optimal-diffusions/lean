import SqrtDiffusion.Algorithm.Execution.ExactCoarseStartupCovariance
import SqrtDiffusion.Algorithm.Execution.ExactCoarsePredictorCertificate

/-! # The complete exact-score predictor certificate on a coarse interval

`prop:exact-predictor-certificate` for the direct coarse construction.  Under the literal earlier-good
prefix of the whole coarse execution (accepted tests without false decisions and the nominal exponential
moments, `ExactCoarseTrajectoryGoodPrefix`), the actual returned candidate satisfies:

* the covariance bound `|C_u(Z^P(u))|_F ≤ 7584 L_h` at every real time of the interval;
* the exponential moment bound `eq:exp-moment` at every real time, with budget `1700 L_1^6 d_1`;
* the residual bound and the polynomial derivative bound `eq:exact-predictor-derivative` almost everywhere,
  and with genuine one-sided derivatives (carrying both bounds) at every shared endpoint.

The residual and derivative parts are the earlier `ExactCoarsePredictorCertificate`; the covariance and
exponential moment parts compose `ExactCoarseTrajectory`, `ExactCoarseRealMoment` (panels) and
`ExactCoarseStartupCovariance` (startup).  No hypothesis is added to the good prefix.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J →
  EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs p.common.J w)
include hc hC hlo hhi hg

/-- The covariance of the final candidate on the whole coarse interval (panels and startup). -/
theorem exactCoarseReturned_covariance {u : ℝ} (hu : u∈Icc s (s+h)) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)))≤7584*p.tolerance h := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have hX := exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg
  simp only [hX]
  rw [← directCoarseStartupInterval_union_panels p.common.two_le_J s hh] at hu
  rcases hu with hu | hu
  · exact (exactCoarseStartup_certificates p Cstar prior s h z g0 g1 gs hc hC hlo hhi p.common.J w hg
      p.common.J hu).1
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hu
    exact exactCoarseTrajectory_covariance p Cstar prior s h z g0 g1 gs hc.1 hC hlo hhi p.common.J w hg
      le_rfl p.common.J le_rfl q hq

/-- The exponential moment bound `eq:exp-moment` for the final candidate on the whole coarse interval,
with the manuscript's `L_1^C d_1` budget (`C = 6`). -/
theorem exactCoarseReturned_exp_moment {u : ℝ} (hu : u∈Icc s (s+h)) :
    PosteriorExpMoment prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)
      (1/1920) (1700*p.common.L1^6*p.common.d1) := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have hX := exactCoarseReturnedCurve_eq p Cstar prior s h z g0 g1 gs w hg
  have hJ : (p.common.J:ℝ)^3≤p.common.L1^6 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) (p.common.directOmega_J_le hc.1.1) 3
    rwa [← pow_mul] at this
  have hd := p.common.d1_pos
  simp only [hX]
  rw [← directCoarseStartupInterval_union_panels p.common.two_le_J s hh] at hu
  rcases hu with hu | hu
  · exact (exactCoarseStartup_certificates p Cstar prior s h z g0 g1 gs hc hC hlo hhi p.common.J w hg
      p.common.J hu).2.mono_budget (by nlinarith)
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hu
    exact (exactCoarseTrajectory_real_moment p Cstar prior s h z g0 g1 gs hc.1 hC hlo hhi p.common.J w hg
      le_rfl p.common.J le_rfl q hq).mono_budget (by nlinarith)

omit hc hC hhi hg in
/-- The polynomial derivative budget `L_1^{C_Ω} sqrt(L_h/𝔏_2)` of `eq:exact-predictor-derivative`. -/
def exactCoarseDerivativeBound : ℝ :=
  p.common.L1^directCoarseOmegaExponent*Real.sqrt (p.tolerance h/p.common.L2)

/-- **The complete exact-score predictor certificate on a coarse interval**
(`prop:exact-predictor-certificate`, coarse case), for the actual returned candidate `X` under the
literal earlier-good prefix of the whole coarse execution.

1. covariance `|C_u(X u)|_F ≤ 7584 L_h` and
2. the exponential moment bound `eq:exp-moment` (exponent `1/1920`, budget `1700 L_1^6 d_1`), at every real
   time of `[s, s+h]`;
3. almost everywhere, differentiability, the residual bound `‖X' - m_u(X)‖ ≤ ε_h/4` and the polynomial
   derivative bound `eq:exact-predictor-derivative`;
4. the same two bounds for the derivative within each closed panel, endpoints included;
5. the startup derivative is the Euler derivative, with residual `≤ ε_h/4`;
6. genuine right and left derivatives at every panel endpoint and both one-sided derivatives at the startup
   join, each satisfying both bounds;
7. every ordinary derivative that exists satisfies the polynomial bound. -/
theorem exactCoarsePredictorCertificate_full :
    (∀ u∈Icc s (s+h), Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)))≤7584*p.tolerance h) ∧
    (∀ u∈Icc s (s+h), PosteriorExpMoment prior u
      (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)
      (1/1920) (1700*p.common.L1^6*p.common.d1)) ∧
    (∀ᵐ u ∂(volume.restrict (Icc s (s+h))),
      DifferentiableAt ℝ (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u ∧
      ‖deriv (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u-
        Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤
          p.epsilon h/4 ∧
      ‖deriv (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) u-
        Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) ∧
    (∀ (q : Fin p.common.J) (u : ℝ), u∈directCoarsePanel p.common.J s h q →
      HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u)
        (directCoarsePanel p.common.J s h q) u ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
        Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤
          p.epsilon h/4 ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
        Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) ∧
    (∀ u : ℝ, u∈directCoarseStartupInterval p.common.J s h →
      HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (Real.exp (u-s) • Channel.posteriorMean prior s (z w))
        (directCoarseStartupInterval p.common.J s h) u ∧
      ‖Real.exp (u-s) • Channel.posteriorMean prior s (z w)-
        Channel.posteriorMean prior u (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w u)‖≤
          p.epsilon h/4) ∧
    (∀ q : Fin p.common.J,
      HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.castSucc))
        (Ici (directCoarseEndpoint p.common.J s h q.castSucc))
        (directCoarseEndpoint p.common.J s h q.castSucc) ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.castSucc)-
        Channel.posteriorMean prior (directCoarseEndpoint p.common.J s h q.castSucc)
          (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w
            (directCoarseEndpoint p.common.J s h q.castSucc))‖≤p.epsilon h/4 ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.castSucc)-
        Real.exp (directCoarseEndpoint p.common.J s h q.castSucc-s) •
          Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) ∧
    (∀ q : Fin p.common.J,
      HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.succ))
        (Iic (directCoarseEndpoint p.common.J s h q.succ))
        (directCoarseEndpoint p.common.J s h q.succ) ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.succ)-
        Channel.posteriorMean prior (directCoarseEndpoint p.common.J s h q.succ)
          (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w
            (directCoarseEndpoint p.common.J s h q.succ))‖≤p.epsilon h/4 ∧
      ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q
          (directCoarseEndpoint p.common.J s h q.succ)-
        Real.exp (directCoarseEndpoint p.common.J s h q.succ-s) •
          Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) ∧
    (HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (Real.exp (s+directCoarseStartup p.common.J h-s) • Channel.posteriorMean prior s (z w))
        (Iic (s+directCoarseStartup p.common.J h)) (s+directCoarseStartup p.common.J h) ∧
      HasDerivWithinAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w)
        (Channel.posteriorMean prior (s+directCoarseStartup p.common.J h)
          (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w
            (s+directCoarseStartup p.common.J h)))
        (Ici (s+directCoarseStartup p.common.J h)) (s+directCoarseStartup p.common.J h) ∧
      ‖Channel.posteriorMean prior (s+directCoarseStartup p.common.J h)
          (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w
            (s+directCoarseStartup p.common.J h))-
        Real.exp (s+directCoarseStartup p.common.J h-s) •
          Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) ∧
    (∀ u : ℝ, u∈Icc s (s+h) → ∀ d : EuclideanSpace ℝ (Fin data.d),
      HasDerivAt (exactCoarseReturnedCurve p Cstar prior s h z g0 g1 gs w) d u →
      ‖d-Real.exp (u-s) • Channel.posteriorMean prior s (z w)‖≤exactCoarseDerivativeBound p h) := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have hpanel (q : Fin p.common.J) {u : ℝ} (hu : u∈directCoarsePanel p.common.J s h q) :=
    exactCoarseReturned_panel_certificate p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg q hu
  have hleft (q : Fin p.common.J) : directCoarseEndpoint p.common.J s h q.castSucc∈
      directCoarsePanel p.common.J s h q :=
    ⟨le_rfl, (sub_pos.mp (directCoarsePanel_width_pos p.common.J s hh q)).le⟩
  have hright (q : Fin p.common.J) : directCoarseEndpoint p.common.J s h q.succ∈
      directCoarsePanel p.common.J s h q :=
    ⟨(sub_pos.mp (directCoarsePanel_width_pos p.common.J s hh q)).le, le_rfl⟩
  refine ⟨fun u hu => exactCoarseReturned_covariance p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu,
    fun u hu => exactCoarseReturned_exp_moment p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu,
    exactCoarseReturned_ae_certificate p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg,
    fun q u hu => hpanel q hu,
    fun u hu => exactCoarseReturned_startup_certificate p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu,
    fun q => ⟨exactCoarseReturned_right_derivative p Cstar prior s h z g0 g1 gs hlo w hg q,
      (hpanel q (hleft q)).2.1, (hpanel q (hleft q)).2.2⟩,
    fun q => ⟨exactCoarseReturned_left_derivative p Cstar prior s h z g0 g1 gs hlo w hg q,
      (hpanel q (hright q)).2.1, (hpanel q (hright q)).2.2⟩,
    ?_, fun u hu d hd =>
      exactCoarseReturned_centered_derivative p Cstar prior s h z g0 g1 gs hc hC hlo hhi w hg hu d hd⟩
  -- the startup join: identify the right derivative with the first panel's derivative
  obtain ⟨hl, hr⟩ := exactCoarseReturned_startup_join p Cstar prior s h z g0 g1 gs hlo w hg
  let q0 : Fin p.common.J := ⟨0, by have := p.common.two_le_J; omega⟩
  have ht0 : directCoarseEndpoint p.common.J s h q0.castSucc = s+directCoarseStartup p.common.J h := by
    simp [q0, directCoarseEndpoint]
  have hr0 := exactCoarseReturned_right_derivative p Cstar prior s h z g0 g1 gs hlo w hg q0
  rw [ht0] at hr0
  have heq := (uniqueDiffWithinAt_Ici (s+directCoarseStartup p.common.J h)).eq_deriv _ hr hr0
  refine ⟨hl, hr, ?_⟩
  have hb := (hpanel q0 (hleft q0)).2.2
  rw [ht0] at hb
  rwa [heq]

end SqrtDiffusion.Algorithm.Execution
