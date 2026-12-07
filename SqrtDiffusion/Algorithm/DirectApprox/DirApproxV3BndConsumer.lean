import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndWork

/-! # Boundary certificates for the literal zero-round Euler execution

The program is the existing `finePredictorProgram ... 0`: its single physical
score call supplies the raw normalized cache and its returned `none` tag stores
the Euler curve. These consumers add no predictor, test, seed or oracle call.

The positive-length certificate consumes only the original starting moment and
the complement of the actual cache-error event. The failure estimate retains
the supplied measure `μ ≤ q_s` without normalization or a claim of adaptive
domination. No dispatcher, corrector, or global-budget result is asserted.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.Execution
open DirApproxV3BndExecution

variable (S : DirApproxSchedData)
local notation "E" => EuclideanSpace ℝ (Fin S.data.d)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- The strict error event of the cache actually returned by the program. -/
def cacheFailureSet (score : ℝ → E → E) (s h : ℝ) : Set E :=
  {z | S.bndE < ‖returnedCache S.sched.common.two_le_J score s h z -
    Channel.posteriorMean prior s z‖}

theorem cacheFailureSet_eq (score : ℝ → E → E) (s h : ℝ) :
    cacheFailureSet S prior score s h =
      {z | S.bndE < ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score) s z‖} := by
  ext z
  simp only [cacheFailureSet, mem_ofPred_eq, returnedCache_eq, Tests.meanHistoryScoreError]

/-- The certificate refers to evaluation and derivative of the actual stored
return value, including the weakened moment constants of the analytic supplier. -/
def BoundaryCertificateAt (score : ℝ → E → E) (s h : ℝ) (z : E) : Prop :=
  ∀ u ∈ Icc s (s + h),
    HasDerivAt (returnedCurve S.sched.common.two_le_J score s h z)
      (returnedVelocity S.sched.common.two_le_J score s h z u) u ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (returnedCurve S.sched.common.two_le_J score s h z u))) ≤
        fineLocalCovConstant S.X.cm S.X.Cm * S.d1 ∧
    LocalMoments prior u (returnedCurve S.sched.common.two_le_J score s h z u)
      (S.X.cm / 72) ((18 + S.X.cm) * S.X.Cm) S.d1 ∧
    ‖returnedVelocity S.sched.common.two_le_J score s h z u -
      Channel.posteriorMean prior u (returnedCurve S.sched.common.two_le_J score s h z u)‖ ≤
        4 * S.bndE

/-- Execution-linked positive boundary certificate. No score measurability or
later-point moment premise is needed for this pointwise conclusion. -/
theorem certificate (score : ℝ → E → E) (s h : ℝ)
    (hh : 0 < h) (hf : h ≤ S.hF) (z : E)
    (hm : LocalMoments prior s z S.X.cm S.X.Cm S.d1)
    (hgood : z ∉ cacheFailureSet S prior score s h) :
    BoundaryCertificateAt S prior score s h z := by
  have hcache : ‖Oracle.normalizedField score s z - Channel.posteriorMean prior s z‖ ≤ S.bndE := by
    have hn : ¬ S.bndE < ‖returnedCache S.sched.common.two_le_J score s h z -
        Channel.posteriorMean prior s z‖ := hgood
    simpa only [returnedCache_eq] using le_of_not_gt hn
  intro u hu
  obtain ⟨hcov, hmom, hres⟩ := DirApproxV3Bnd.bnd_certificate S prior s h z
    (Oracle.normalizedField score s z) hh hf hm hcache hu
  refine ⟨hasDerivAt_returnedCurve S.sched.common.two_le_J score s h z u, ?_, ?_, ?_⟩
  · simpa only [returnedCurve_eq, directEulerCurve] using hcov
  · simpa only [returnedCurve_eq, directEulerCurve] using hmom
  · simpa only [returnedCurve_eq, directEulerCurve, returnedVelocity_eq] using
      hres.trans (DirApproxV3Bnd.bnd_residual_le_four_E S hh hf)

theorem measurableSet_cacheFailureSet (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) (s h : ℝ) :
    MeasurableSet (cacheFailureSet S prior score s h) := by
  rw [cacheFailureSet_eq]
  exact measurableSet_lt measurable_const
    (Tests.measurable_meanHistoryScoreError prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) s).norm

/-- The same unnormalized measure appears in the premise and conclusion.
Only the actual query time `s` must be at most `umax`; `h` is unrestricted. -/
theorem cacheFailure_le (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) {umax εsc s : ℝ} (h : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hs : s ≤ umax) (μ : Measure E) (hμ : μ ≤ Channel.outputLaw prior s) :
    μ (cacheFailureSet S prior score s h) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) := by
  rw [cacheFailureSet_eq]
  exact bnd_cache_failure_le S prior (Oracle.normalizedField score)
    (Oracle.measurable_normalizedField hscore) hass hs μ hμ

/-- Local certificate and actual cache-exception allowance, with no bound on
failure of the separate starting-moment premise. -/
theorem certificate_and_failure (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) {umax εsc s h : ℝ}
    (hh : 0 < h) (hf : h ≤ S.hF)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hs : s ≤ umax) (μ : Measure E) (hμ : μ ≤ Channel.outputLaw prior s) :
    MeasurableSet (cacheFailureSet S prior score s h) ∧
    μ (cacheFailureSet S prior score s h) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) ∧
    ∀ z, LocalMoments prior s z S.X.cm S.X.Cm S.d1 →
      z ∉ cacheFailureSet S prior score s h → BoundaryCertificateAt S prior score s h z :=
  ⟨measurableSet_cacheFailureSet S prior score hscore s h,
    cacheFailure_le S prior score hscore h hass hs μ hμ,
    fun z hm hg => certificate S prior score s h hh hf z hm hg⟩

/-- The exact physical score removes the cache error, including at zero length.
This does not assert vanishing positive-time Euler discretization error. -/
theorem cacheFailureSet_exact (s h : ℝ) :
    cacheFailureSet S prior (exactVarianceScore prior) s h = ∅ := by
  ext z
  simp only [cacheFailureSet, mem_ofPred_eq, returnedCache_eq,
    normalizedField_exactVarianceScore, sub_self, norm_zero, mem_empty_iff_false,
    iff_false, not_lt]
  exact S.bndE_nonneg

theorem certificate_exact (s h : ℝ) (hh : 0 < h) (hf : h ≤ S.hF) (z : E)
    (hm : LocalMoments prior s z S.X.cm S.X.Cm S.d1) :
    BoundaryCertificateAt S prior (exactVarianceScore prior) s h z := by
  apply certificate S prior (exactVarianceScore prior) s h hh hf z hm
  rw [cacheFailureSet_exact]
  simp

end SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer
