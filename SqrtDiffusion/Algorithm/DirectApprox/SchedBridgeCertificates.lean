import SqrtDiffusion.Algorithm.Execution.ExactCoarsePredictorFull
import SqrtDiffusion.Algorithm.Execution.FinePredictorCertificate
import SqrtDiffusion.Parameters.SchedBridgeScales

/-! # Schedule bridge: the exact-score predictor certificates for the general schedule

`prop:exact-predictor-certificate` of `main_upper_v2` (`predictor_exact_scores.tex`, ~l.929) holds "for
either parameter schedule", the exact schedule `eq:exact-schedule` or the general schedule `eq:schedule`.

The Lean certificates `exactCoarsePredictorCertificate_full` and `exactFineCandidate_certificate` are stated
for `p : ExactSchedule c data`.  An `ExactSchedule` has no fields (`schedBridge_exact_unique`); the theorems
read only `p.common.{J,L1,L2,d1,d2}`, `p.hF`, `p.hC`, `p.tolerance h`, `p.epsilon h`, where

* `p.hF` enters through `hlo : p.hF ≤ h` (coarse), `hh : h ≤ p.hF` (fine) and the fine derivative budget;
* `p.hC` enters only through `hhi : h ≤ p.hC`;
* `p.tolerance h = L_h` enters through the good prefix and the covariance/derivative budgets;
* `p.epsilon h` enters only as the *upper* bound `ε_h/4` of the residual conclusions (and the calibration
  `DirectCoarseResidualCalibration`/`DirectFineResidualCalibration` is a predicate on `Constants` alone).

For admissible `SchedBridgeData` (same `h_f`, `h_c ≤ h_c^{ex}`, `η ≥ η^{ex}`; both schedules qualify) the
certificates therefore follow from the exact ones applied to `schedBridgeExact c data`, with the residual
bound weakened from `ε_h^{ex}/4` to `ε_h/4` (monotone).  The exact proofs are reused as they stand.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open Posterior Predictor Parameters Algorithm.Execution

variable {c : Constants} {data : ProblemData}

/-- The derivative budget `𝔏₁^{C_Ω} √(L/𝔏₂)` of `eq:exact-predictor-derivative` (coarse case). -/
def schedBridgeDerivativeBound (c : Constants) (data : ProblemData) (L : ℝ) : ℝ :=
  (Common.mk c data).L1 ^ directCoarseOmegaExponent * Real.sqrt (L / (Common.mk c data).L2)

/-- The good prefix of the coarse execution (earlier tests accepted without false decisions, nominal
exponential moments), in terms of the bridge data: the same predicate as
`ExactCoarseTrajectoryGoodPrefix`, with `L_h` and the counts read from `D`. -/
def SchedBridgeCoarseGoodPrefix {H : Type*} (D : SchedBridgeData c data) (Cstar : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (s h : ℝ)
    (z : H → EuclideanSpace ℝ (Fin data.d))
    (g0 g1 : H → Fin D.common.J → EuclideanSpace ℝ (Fin data.d))
    (gs : H → Fin D.common.J → HullIndex D.common.J → Fin D.common.J →
      EuclideanSpace ℝ (Fin data.d)) (w : H) : Prop :=
  CoarseTrajectoryGoodPrefix prior s h (1 / D.common.L2 ^ 2) (D.tolerance h) (16 * D.common.d1)
    (z w) D.common.J
    (coarseEulerRecord D.common.two_le_J s h Cstar (1 / D.common.L2 ^ 2) (D.tolerance h)
      (1 / D.common.L2) z g0 g1 gs prior w)

/-- The conclusions of `prop:exact-predictor-certificate` on a coarse interval `[s, s+h]` for a candidate
curve `X` started at `(s, z₀)`: covariance `≤ 7584 L`, the exponential moment bound (exponent `1/1920`,
budget `1700 𝔏₁⁶ 𝔡₁`), residual `≤ ε` and the polynomial derivative bound almost everywhere, on each closed
panel (endpoints included), on the startup interval, both one-sided derivatives at every panel endpoint and
at the startup join, and the derivative bound for every ordinary derivative. -/
structure SchedBridgeCoarseCertificate (c : Constants) (data : ProblemData)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (s h : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin data.d)) (X : ℝ → EuclideanSpace ℝ (Fin data.d)) (L ε : ℝ) : Prop where
  covariance : ∀ u ∈ Icc s (s + h),
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (X u))) ≤ 7584 * L
  exp_moment : ∀ u ∈ Icc s (s + h),
    PosteriorExpMoment prior u (X u) (1 / 1920) (1700 * (Common.mk c data).L1 ^ 6 * (Common.mk c data).d1)
  ae_residual : ∀ᵐ u ∂(volume.restrict (Icc s (s + h))),
    DifferentiableAt ℝ X u ∧
      ‖deriv X u - Channel.posteriorMean prior u (X u)‖ ≤ ε ∧
      ‖deriv X u - Real.exp (u - s) • Channel.posteriorMean prior s z₀‖ ≤
        schedBridgeDerivativeBound c data L
  panel : ∀ (q : Fin (Common.mk c data).J) (u : ℝ),
    u ∈ directCoarsePanel (Common.mk c data).J s h q →
      HasDerivWithinAt X
        (coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q u)
        (directCoarsePanel (Common.mk c data).J s h q) u ∧
      ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q u -
        Channel.posteriorMean prior u (X u)‖ ≤ ε ∧
      ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q u -
        Real.exp (u - s) • Channel.posteriorMean prior s z₀‖ ≤ schedBridgeDerivativeBound c data L
  startup : ∀ u : ℝ, u ∈ directCoarseStartupInterval (Common.mk c data).J s h →
    HasDerivWithinAt X (Real.exp (u - s) • Channel.posteriorMean prior s z₀)
      (directCoarseStartupInterval (Common.mk c data).J s h) u ∧
    ‖Real.exp (u - s) • Channel.posteriorMean prior s z₀ - Channel.posteriorMean prior u (X u)‖ ≤ ε
  right_endpoint : ∀ q : Fin (Common.mk c data).J,
    HasDerivWithinAt X
      (coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.castSucc))
      (Ici (directCoarseEndpoint (Common.mk c data).J s h q.castSucc))
      (directCoarseEndpoint (Common.mk c data).J s h q.castSucc) ∧
    ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.castSucc) -
      Channel.posteriorMean prior (directCoarseEndpoint (Common.mk c data).J s h q.castSucc)
        (X (directCoarseEndpoint (Common.mk c data).J s h q.castSucc))‖ ≤ ε ∧
    ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.castSucc) -
      Real.exp (directCoarseEndpoint (Common.mk c data).J s h q.castSucc - s) •
        Channel.posteriorMean prior s z₀‖ ≤ schedBridgeDerivativeBound c data L
  left_endpoint : ∀ q : Fin (Common.mk c data).J,
    HasDerivWithinAt X
      (coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.succ))
      (Iic (directCoarseEndpoint (Common.mk c data).J s h q.succ))
      (directCoarseEndpoint (Common.mk c data).J s h q.succ) ∧
    ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.succ) -
      Channel.posteriorMean prior (directCoarseEndpoint (Common.mk c data).J s h q.succ)
        (X (directCoarseEndpoint (Common.mk c data).J s h q.succ))‖ ≤ ε ∧
    ‖coarseCanonicalPanelDerivative prior (Common.mk c data).two_le_J s h z₀ (Common.mk c data).J q
        (directCoarseEndpoint (Common.mk c data).J s h q.succ) -
      Real.exp (directCoarseEndpoint (Common.mk c data).J s h q.succ - s) •
        Channel.posteriorMean prior s z₀‖ ≤ schedBridgeDerivativeBound c data L
  startup_join :
    HasDerivWithinAt X
        (Real.exp (s + directCoarseStartup (Common.mk c data).J h - s) • Channel.posteriorMean prior s z₀)
        (Iic (s + directCoarseStartup (Common.mk c data).J h))
        (s + directCoarseStartup (Common.mk c data).J h) ∧
      HasDerivWithinAt X
        (Channel.posteriorMean prior (s + directCoarseStartup (Common.mk c data).J h)
          (X (s + directCoarseStartup (Common.mk c data).J h)))
        (Ici (s + directCoarseStartup (Common.mk c data).J h))
        (s + directCoarseStartup (Common.mk c data).J h) ∧
      ‖Channel.posteriorMean prior (s + directCoarseStartup (Common.mk c data).J h)
          (X (s + directCoarseStartup (Common.mk c data).J h)) -
        Real.exp (s + directCoarseStartup (Common.mk c data).J h - s) •
          Channel.posteriorMean prior s z₀‖ ≤ schedBridgeDerivativeBound c data L
  centered_derivative : ∀ u : ℝ, u ∈ Icc s (s + h) → ∀ d : EuclideanSpace ℝ (Fin data.d),
    HasDerivAt X d u →
      ‖d - Real.exp (u - s) • Channel.posteriorMean prior s z₀‖ ≤ schedBridgeDerivativeBound c data L

namespace SchedBridgeCoarseCertificate
variable {prior : Measure (EuclideanSpace ℝ (Fin data.d))} [IsProbabilityMeasure prior] {s h : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin data.d)} {X : ℝ → EuclideanSpace ℝ (Fin data.d)} {L ε L' ε' : ℝ}

/-- The certificate is monotone in the tolerance `L` and in the residual bound `ε`. -/
theorem mono (hX : SchedBridgeCoarseCertificate c data prior s h z₀ X L ε) (hL : L ≤ L') (hε : ε ≤ ε') :
    SchedBridgeCoarseCertificate c data prior s h z₀ X L' ε' := by
  have hΩ : schedBridgeDerivativeBound c data L ≤ schedBridgeDerivativeBound c data L' := by
    unfold schedBridgeDerivativeBound
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL (Common.L2_pos _).le))
      (pow_nonneg (Common.L1_pos _).le _)
  refine ⟨fun u hu => (hX.covariance u hu).trans (by nlinarith), hX.exp_moment, ?_, ?_, ?_, ?_, ?_, ?_,
    fun u hu d hd => (hX.centered_derivative u hu d hd).trans hΩ⟩
  · filter_upwards [hX.ae_residual] with u hu
    exact ⟨hu.1, hu.2.1.trans hε, hu.2.2.trans hΩ⟩
  · intro q u hu
    obtain ⟨a, b, d⟩ := hX.panel q u hu
    exact ⟨a, b.trans hε, d.trans hΩ⟩
  · intro u hu
    obtain ⟨a, b⟩ := hX.startup u hu
    exact ⟨a, b.trans hε⟩
  · intro q
    obtain ⟨a, b, d⟩ := hX.right_endpoint q
    exact ⟨a, b.trans hε, d.trans hΩ⟩
  · intro q
    obtain ⟨a, b, d⟩ := hX.left_endpoint q
    exact ⟨a, b.trans hε, d.trans hΩ⟩
  · obtain ⟨a, b, d⟩ := hX.startup_join
    exact ⟨a, b, d.trans hΩ⟩

end SchedBridgeCoarseCertificate

section Coarse
variable {H : Type*} (D : SchedBridgeData c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin D.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin D.common.J → HullIndex D.common.J → Fin D.common.J →
  EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32 ≤ Cstar)
variable (w : H)

/-- The good prefix for admissible data is the good prefix of the exact schedule. -/
theorem schedBridgeCoarseGoodPrefix_iff (hD : D.Admissible) :
    SchedBridgeCoarseGoodPrefix D Cstar prior s h z g0 g1 gs w ↔
      ExactCoarseTrajectoryGoodPrefix (schedBridgeExact c data) Cstar prior s h z g0 g1 gs
        (Common.mk c data).J w := by
  unfold SchedBridgeCoarseGoodPrefix ExactCoarseTrajectoryGoodPrefix
  rw [hD.tolerance_eq]
  rfl

/-- The source guards of the generic coarse chain (`CoarseTrajectoryScale`, `3h ≤ log 2`, and
`𝔏₂⁻² ≤ L_h`) hold for admissible data on `D.hF ≤ h ≤ D.hC`.  This is the interface of the generic
`coarseTrajectory_prefix_*` theorems, which take only these scalar facts. -/
theorem schedBridge_coarse_source_guards (hD : D.Admissible) (hcal : CoarseTrajectoryCalibration c Cstar)
    (hC : 32 ≤ Cstar) (hlo : D.hF ≤ h) (hhi : h ≤ D.hC) :
    CoarseTrajectoryScale D.common.J D.common.L2 D.common.d1 h (D.tolerance h) Cstar ∧
      3 * h ≤ Real.log 2 ∧ 0 < 1 / D.common.L2 ^ 2 ∧ 1 / D.common.L2 ^ 2 ≤ D.tolerance h := by
  obtain ⟨hlo', hhi'⟩ := hD.window hlo hhi
  rw [hD.tolerance_eq]
  exact exactCoarseTrajectory_source_guards (schedBridgeExact c data) Cstar h hcal hC hlo' hhi'

include hc hC in
/-- The prior-family premises of the generic coarse chain hold along the good prefix (reuse of
`exactCoarseTrajectory_induction`). -/
theorem schedBridge_coarse_prior_family (hD : D.Admissible) (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
    (hg : SchedBridgeCoarseGoodPrefix D Cstar prior s h z g0 g1 gs w) :
    ∀ n : ℕ, n ≤ D.common.J → CoarseTrajectoryPriorFamily prior D.common.two_le_J s h Cstar
      D.common.L2 D.common.d1 (D.tolerance h) (z w) n := by
  obtain ⟨hlo', hhi'⟩ := hD.window hlo hhi
  rw [hD.tolerance_eq]
  exact exactCoarseTrajectory_induction (schedBridgeExact c data) Cstar prior s h z g0 g1 gs hc.1 hC
    hlo' hhi' (Common.mk c data).J w
    ((schedBridgeCoarseGoodPrefix_iff D Cstar prior s h z g0 g1 gs w hD).1 hg) le_rfl

include hc hC in
/-- **The exact-score predictor certificate on a coarse interval, for admissible schedule data**
(`prop:exact-predictor-certificate`, coarse case, either schedule).  `X` is the canonical candidate `Z^P`
(the actually returned curve of the exact program under the good prefix, `schedBridge_returnedCurve_eq`).
Hypotheses: `D.hF ≤ h ≤ D.hC`; the constants calibration; the good prefix.  Conclusions: covariance
`≤ 7584 L_h`, exponential moment bound, residual `≤ ε_h/4`, polynomial derivative bound, one-sided
derivatives. -/
theorem schedBridge_coarseCertificate (hD : D.Admissible) (hlo : D.hF ≤ h) (hhi : h ≤ D.hC)
    (hg : SchedBridgeCoarseGoodPrefix D Cstar prior s h z g0 g1 gs w) :
    SchedBridgeCoarseCertificate c data prior s h (z w)
      (fun u => canonicalCoarsePicard prior D.common.two_le_J s h D.common.J u (z w))
      (D.tolerance h) (D.epsilon h / 4) := by
  obtain ⟨hlo', hhi'⟩ := hD.window hlo hhi
  have hg' := (schedBridgeCoarseGoodPrefix_iff D Cstar prior s h z g0 g1 gs w hD).1 hg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exactCoarsePredictorCertificate_full (schedBridgeExact c data) Cstar prior s h z g0 g1 gs hc hC
      hlo' hhi' w hg'
  rw [exactCoarseReturnedCurve_eq _ Cstar prior s h z g0 g1 gs w hg'] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hX : SchedBridgeCoarseCertificate c data prior s h (z w)
      (fun u => canonicalCoarsePicard prior D.common.two_le_J s h D.common.J u (z w))
      ((schedBridgeExact c data).tolerance h) ((schedBridgeExact c data).epsilon h / 4) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [hD.tolerance_eq]
  exact hX.mono le_rfl (by linarith [hD.epsilon_ge h])

omit hc hC in
/-- Under the good prefix the actually returned curve of the coarse program is the canonical candidate. -/
theorem schedBridge_returnedCurve_eq (hD : D.Admissible)
    (hg : SchedBridgeCoarseGoodPrefix D Cstar prior s h z g0 g1 gs w) :
    exactCoarseReturnedCurve (schedBridgeExact c data) Cstar prior s h z g0 g1 gs w =
      fun u => canonicalCoarsePicard prior D.common.two_le_J s h D.common.J u (z w) :=
  exactCoarseReturnedCurve_eq _ Cstar prior s h z g0 g1 gs w
    ((schedBridgeCoarseGoodPrefix_iff D Cstar prior s h z g0 g1 gs w hD).1 hg)

end Coarse

section Fine
open Execution
variable (D : SchedBridgeData c data)

/-- **The exact-score predictor certificate on a fine interval, for admissible schedule data**
(`prop:exact-predictor-certificate`, fine case, either schedule), for every `0 < h ≤ D.hF` (shortened boundary
intervals included).  Covariance `≤ D_cov L_h` (`fineLocalCovConstant cm Cm = D_cov`), exponential moment
bound `(cm/72, (18+cm) Cm 𝔡₁)`, residual `≤ ε_h/4`, derivative `≤ 𝔏₁² h_f 𝔡₂^{3/2}`, both one-sided
derivatives.  The constants calibration `DirectFineResidualCalibration` is a predicate on `Constants`. -/
theorem schedBridge_fineCertificate (hD : D.Admissible) {cm Cm : ℝ}
    (hcal : DirectFineResidualCalibration c cm Cm) (hcm : 0 < cm) (hCm : 1 ≤ Cm)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (s h : ℝ) (z : EuclideanSpace ℝ (Fin data.d)) (hh0 : 0 < h) (hh : h ≤ D.hF)
    (hm : LocalMoments prior s z cm Cm D.common.d1) :
    FineCandidateCertificate prior s h z
      (fun u => canonicalFinePicard prior D.common.two_le_J s h D.common.J u z)
      (fineLocalCovConstant cm Cm * D.tolerance h) (cm / 72) ((18 + cm) * Cm * D.common.d1)
      (D.epsilon h / 4) (D.common.L1 ^ 2 * D.hF * (D.common.d2 * Real.sqrt D.common.d2)) := by
  have hex := SqrtDiffusion.Algorithm.exactFineCandidate_certificate (schedBridgeExact c data) hcal hcm hCm
    prior hp s h z hh0 (hD.1 ▸ hh) hm
  rw [hD.tolerance_eq, hD.1]
  exact hex.mono le_rfl le_rfl (by linarith [hD.epsilon_ge h]) le_rfl

end Fine

/-! ### The general schedule `eq:schedule` -/

section Reference
variable (r : ReferenceSchedule c data)

/-- **Coarse exact-score predictor certificate for the general schedule `eq:schedule`**, for every step
`h_f ≤ h ≤ h_c^{gen}` (`h_c^{gen} ≤ h_c^{ex}`, `ε_h^{gen} ≥ ε_h^{ex}`, the same `L_h`). -/
theorem schedBridge_reference_coarseCertificate {H : Type*} (Cstar : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (s h : ℝ)
    (z : H → EuclideanSpace ℝ (Fin data.d))
    (g0 g1 : H → Fin r.common.J → EuclideanSpace ℝ (Fin data.d))
    (gs : H → Fin r.common.J → HullIndex r.common.J → Fin r.common.J → EuclideanSpace ℝ (Fin data.d))
    (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32 ≤ Cstar)
    (hlo : r.hF ≤ h) (hhi : h ≤ r.hC) (w : H)
    (hg : SchedBridgeCoarseGoodPrefix r.schedBridgeData Cstar prior s h z g0 g1 gs w) :
    SchedBridgeCoarseCertificate c data prior s h (z w)
      (fun u => canonicalCoarsePicard prior r.common.two_le_J s h r.common.J u (z w))
      (r.tolerance h) (r.epsilon h / 4) := by
  have := schedBridge_coarseCertificate r.schedBridgeData Cstar prior s h z g0 g1 gs hc hC w
    r.schedBridgeData_admissible hlo hhi hg
  rwa [r.schedBridgeData_epsilon] at this

/-- **Fine exact-score predictor certificate for the general schedule `eq:schedule`**, for every
`0 < h ≤ h_f` (`h_f` is the same for both schedules). -/
theorem schedBridge_reference_fineCertificate {cm Cm : ℝ}
    (hcal : DirectFineResidualCalibration c cm Cm) (hcm : 0 < cm) (hCm : 1 ≤ Cm)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (s h : ℝ) (z : EuclideanSpace ℝ (Fin data.d)) (hh0 : 0 < h) (hh : h ≤ r.hF)
    (hm : LocalMoments prior s z cm Cm r.common.d1) :
    FineCandidateCertificate prior s h z
      (fun u => canonicalFinePicard prior r.common.two_le_J s h r.common.J u z)
      (fineLocalCovConstant cm Cm * r.tolerance h) (cm / 72) ((18 + cm) * Cm * r.common.d1)
      (r.epsilon h / 4) (r.common.L1 ^ 2 * r.hF * (r.common.d2 * Real.sqrt r.common.d2)) := by
  have := schedBridge_fineCertificate r.schedBridgeData r.schedBridgeData_admissible hcal hcm hCm prior
    hp s h z hh0 hh hm
  rwa [r.schedBridgeData_epsilon] at this

end Reference

end SqrtDiffusion.Algorithm.DirectApprox

/-! Review note: the coarse certificates above take the exact-score program's good-prefix event as hypothesis
(inherited from `exactCoarsePredictorCertificate_full`), not the manuscript's "four posterior certificates plus
exponential moments" derived from the approximate tests; that derivation is open (see
`docs/implementation/T5-schedule-bridge.md`). -/
