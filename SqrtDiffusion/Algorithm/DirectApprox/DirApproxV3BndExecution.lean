import SqrtDiffusion.Algorithm.Execution.FinePredictorEdges
import SqrtDiffusion.Algorithm.Execution.FinePredictorMeasurable
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Posterior.EulerDensity

/-!
# The existing one-query Euler execution at a boundary interval

The program is the already defined `finePredictorProgram` with zero rounds.
Its single physical score reply supplies the normalized cache, and its stored
`none` tag denotes the Euler curve. No new executor, random seed, test or
dispatcher branch is introduced here. The interval length may be zero; then
the ambient derivative is still the cache, and the single query is retained.

These execution and measurability identities do not assert a predictor
certificate, an adaptive starting-law bound, or a corrected sampler law.
-/

noncomputable section
open MeasureTheory Set

namespace SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution

open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Predictor

universe u v
variable {ι : Type u} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι

/-- The literal existing zero-round execution, including its full raw trace. -/
abbrev boundaryRun (hJ : 2 ≤ J) (score : ℝ → E → E) (s h : ℝ) (z : E) :
    (E × FineStored J ι) × List (ScoreEvent ι) :=
  run score (finePredictorProgram hJ s h z 0)

/-- The cache returned by that execution. -/
def returnedCache (hJ : 2 ≤ J) (score : ℝ → E → E) (s h : ℝ) (z : E) : E :=
  (boundaryRun hJ score s h z).1.1

/-- Read the actual returned finite record using the existing stored-curve reader. -/
def returnedCurve (hJ : 2 ≤ J) (score : ℝ → E → E) (s h : ℝ) (z : E) (u : ℝ) : E :=
  let r := boundaryRun hJ score s h z
  fineStoredEval hJ s h z r.1.1 r.1.2 u

/-- The Euler velocity computed purely from the returned cache. -/
def returnedVelocity (hJ : 2 ≤ J) (score : ℝ → E → E) (s h : ℝ) (z : E) (u : ℝ) : E :=
  Real.exp (u - s) • returnedCache hJ score s h z

variable (hJ : 2 ≤ J)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- The complete run: one physical score evaluation at the original starting point. -/
theorem boundaryRun_eq :
    boundaryRun hJ score s h z =
      ((Oracle.normalizedField score s z, (none : FineStored J ι)),
        [((⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι)),
          score (Oracle.noiseVariance s) (Oracle.noiseScale s • z))]) :=
  finePredictor_zero_rounds hJ s h z score

@[simp] theorem returnedCache_eq :
    returnedCache hJ score s h z = Oracle.normalizedField score s z :=
  run_finePredictor_cache hJ s h z score 0

@[simp] theorem returnedCurve_eq :
    returnedCurve hJ score s h z =
      directEulerCurve s z (Oracle.normalizedField score s z) := by
  funext t
  simp only [returnedCurve, boundaryRun_eq, fineStoredEval_none]

@[simp] theorem returnedVelocity_eq (u : ℝ) :
    returnedVelocity hJ score s h z u =
      Real.exp (u - s) • Oracle.normalizedField score s z := by
  rw [returnedVelocity, returnedCache_eq]

/-- This bound holds on every raw-reply path, not only under a fixed oracle. -/
theorem boundaryProgram_exactCalls :
    ExactCalls 1 (finePredictorProgram hJ s h z 0) := by
  simpa only [Nat.zero_mul, Nat.add_zero] using
    finePredictorProgram_exactCalls hJ s h z 0

@[simp] theorem boundaryRun_count : (boundaryRun hJ score s h z).2.length = 1 :=
  (boundaryProgram_exactCalls hJ s h z).run_length score

theorem boundaryRun_queries :
    (boundaryRun hJ score s h z).2.map Prod.fst =
      [(⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι))] := by
  rw [boundaryRun_eq]
  rfl

theorem hasDerivAt_returnedCurve (u : ℝ) :
    HasDerivAt (returnedCurve hJ score s h z)
      (returnedVelocity hJ score s h z u) u := by
  rw [returnedCurve_eq, returnedVelocity_eq]
  exact hasDerivAt_directEulerCurve s z (Oracle.normalizedField score s z) u

theorem continuous_returnedCurve : Continuous (returnedCurve hJ score s h z) := by
  rw [returnedCurve_eq]
  exact continuous_directEulerCurve s z (Oracle.normalizedField score s z)

@[simp] theorem returnedCurve_start : returnedCurve hJ score s h z s = z := by
  rw [returnedCurve_eq, directEulerCurve_self]

@[simp] theorem returnedVelocity_start :
    returnedVelocity hJ score s h z s = returnedCache hJ score s h z := by
  simp only [returnedVelocity, sub_self, Real.exp_zero, one_smul]

/-- At zero length the endpoint is the start; the ambient derivative remains
the cache and execution still makes its one physical query. -/
theorem zero_length_semantics :
    returnedCurve hJ score s 0 z s = z ∧
      HasDerivAt (returnedCurve hJ score s 0 z) (Oracle.normalizedField score s z) s ∧
      (boundaryRun hJ score s 0 z).2.length = 1 := by
  refine ⟨returnedCurve_start hJ score s 0 z, ?_, boundaryRun_count hJ score s 0 z⟩
  simpa only [returnedVelocity_eq, sub_self, Real.exp_zero, one_smul] using
    hasDerivAt_returnedCurve hJ score s 0 z s

/-- A zero-length time integral vanishes, without claiming that its pointwise
residual or ambient derivative vanishes. -/
theorem zero_length_integral_residual (target : ℝ → E → E) :
    (∫ u in Icc s (s + 0),
      ‖returnedVelocity hJ score s 0 z u -
        target u (returnedCurve hJ score s 0 z u)‖ ^ 2) = 0 := by
  simp only [add_zero, Icc_self, Measure.restrict_singleton', integral_zero_measure]

section Measurability

variable (hscore : Measurable (Function.uncurry score))
include hscore

theorem measurable_boundaryRun : Measurable (boundaryRun hJ score s h) :=
  measurable_finePredictor_run hJ s h score hscore 0

theorem measurable_returnedCache : Measurable (returnedCache hJ score s h) := by
  have heq : returnedCache hJ score s h = fun z => Oracle.normalizedField score s z :=
    funext (returnedCache_eq hJ score s h)
  rw [heq]
  exact measurable_fineCache s score hscore

theorem measurable_returnedCurve (u : ℝ) :
    Measurable (fun z : E => returnedCurve hJ score s h z u) := by
  simp only [returnedCurve_eq, directEulerCurve]
  exact measurable_id.add
    ((measurable_fineCache s score hscore).const_smul (Real.exp (u - s) - 1))

theorem measurable_returnedVelocity (u : ℝ) :
    Measurable (fun z : E => returnedVelocity hJ score s h z u) := by
  simp only [returnedVelocity_eq]
  exact (measurable_fineCache s score hscore).const_smul (Real.exp (u - s))

/-- The original history is retained by the deterministic run, without a law
change or an independence premise. -/
theorem measurable_historyRun {H : Type v} [MeasurableSpace H]
    (zOf : H → E) (hz : Measurable zOf) :
    Measurable (fun w => (w, boundaryRun hJ score s h (zOf w))) :=
  measurable_id.prodMk ((measurable_boundaryRun hJ score s h hscore).comp hz)

end Measurability

section ExactScore

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

@[simp] theorem returnedCache_exact :
    returnedCache hJ (exactVarianceScore prior) s h z = Channel.posteriorMean prior s z := by
  rw [returnedCache_eq, normalizedField_exactVarianceScore]

theorem cache_error_exact :
    returnedCache hJ (exactVarianceScore prior) s h z - Channel.posteriorMean prior s z = 0 := by
  rw [returnedCache_exact, sub_self]

/-- Exact scores give the exact Euler curve, not a zero positive-time residual. -/
theorem returnedCurve_exact (u : ℝ) :
    returnedCurve hJ (exactVarianceScore prior) s h z u =
      Posterior.eulerMap prior s (u - s) z := by
  rw [returnedCurve_eq, normalizedField_exactVarianceScore]
  rfl

end ExactScore

end SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution
