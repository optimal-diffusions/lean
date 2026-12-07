import SqrtDiffusion.Algorithm.Execution.ApproxRecords
import SqrtDiffusion.Tests.MixedTimeScoreAlgebra
import SqrtDiffusion.Tests.MeanDisplacement
import SqrtDiffusion.Tests.StoredEulerEqualTimeHistory

/-! # The mixed-time Jeffreys test, the mean displacement statistic and the equal-time statistic

`sec:approximate-mixed-time-construction`: four score evaluations, an antithetic pair at each of the
two nominal points `(s, z)` (scale factor `v₀ = 1`) and `(u₊, Z^E(u₊))` (scale factor `v₁ = v`),
with the shared cached estimate `m̂_s^cache` as anchor.  The program returns the stored replies, the
components `F̂_j` and the statistic `Ŝ_mix = (v - 1)(F̂₁ - F̂₀)`, and its interpreted statistic is
literally `Tests.approximateMixedTimeStatistic (Oracle.normalizedField score)`.

The mean displacement statistic and the equal-time statistic need no further instructions: they are
computed from the Euler look-ahead estimate (one coarse estimate record, computed once and reused)
and from the estimate at an auxiliary point.  `approxMeanDisplacement` and `approxEqualTime` are
literally `Tests.meanDisplacementStatistic` and `Tests.equalTimeEstimateStatistic`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
open scoped RealInnerProductSpace
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Mixed-time test -/

/-- The query point `x^{est,±}_j` of scale `v` at the time `s + log v_j^+`. -/
def approxMixedEvaluation (s : ℝ) (z cache : E) (v a : ℝ) (g : E) :
    Oracle.ScoreEvaluation (ι := ι) :=
  ⟨s + Real.log (Tests.mixedTimeQueryScale v a), Tests.mixedTimeQuery z cache v a g⟩

/-- The two signed evaluations at one nominal point: `+G_j` then `-G_j`. -/
def approxMixedPairProgram (s : ℝ) (z cache : E) (v a : ℝ) (g : E) : ScoreProgram ι (E × E) :=
  (normalizedAsk (approxMixedEvaluation s z cache v a g)).bind fun p =>
    (normalizedAsk (approxMixedEvaluation s z cache v a (-g))).map fun m => (p, m)

/-- Pure assembly of the component `F̂_j` from the two returned values. -/
def approxMixedComponentOfReplies (z cache : E) (v a : ℝ) (g : E) (r : E × E) : ℝ :=
  let off₁ := (Tests.mixedTimeQueryScale v a)⁻¹ • r.1 - cache
  let off₂ := (Tests.mixedTimeQueryScale v a)⁻¹ • r.2 - cache
  ⟪Tests.cachedResidual z cache, (1 / 2 : ℝ) • (off₁ + off₂)⟫ -
    v / (2 * Real.sqrt a) * ⟪g, off₁ - off₂⟫

/-- Stored data of the mixed-time test. -/
structure ApproxMixedRecord (ι : Type u) where
  seeds : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  replies₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  replies₁ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  F₀ : ℝ
  F₁ : ℝ
  statistic : ℝ
  evaluations : List (Oracle.ScoreEvaluation (ι := ι))

/-- The mixed-time test: the pair at the starting point, then the pair at the Euler look-ahead
point of scale factor `v`; `g.1 = G₀`, `g.2 = G₁`. -/
def approxMixedProgram (s : ℝ) (z cache : E) (v a : ℝ) (g : E × E) :
    ScoreProgram ι (ApproxMixedRecord ι) :=
  (approxMixedPairProgram s z cache 1 a g.1).bind fun r₀ =>
    (approxMixedPairProgram s z cache v a g.2).map fun r₁ =>
      ⟨g, r₀, r₁, approxMixedComponentOfReplies z cache 1 a g.1 r₀,
        approxMixedComponentOfReplies z cache v a g.2 r₁,
        (v - 1) * (approxMixedComponentOfReplies z cache v a g.2 r₁ -
          approxMixedComponentOfReplies z cache 1 a g.1 r₀),
        [approxMixedEvaluation s z cache 1 a g.1, approxMixedEvaluation s z cache 1 a (-g.1),
         approxMixedEvaluation s z cache v a g.2, approxMixedEvaluation s z cache v a (-g.2)]⟩

theorem approxMixedPairProgram_exactCalls (s : ℝ) (z cache : E) (v a : ℝ) (g : E) :
    ExactCalls 2 (approxMixedPairProgram s z cache v a g) := by
  simpa [approxMixedPairProgram] using
    (normalizedAsk_exactCalls (approxMixedEvaluation s z cache v a g)).bind _
      (fun p => (normalizedAsk_exactCalls _).map _)

/-- The mixed-time test costs four score evaluations. -/
theorem approxMixedProgram_exactCalls (s : ℝ) (z cache : E) (v a : ℝ) (g : E × E) :
    ExactCalls 4 (approxMixedProgram s z cache v a g) := by
  simpa [approxMixedProgram] using
    (approxMixedPairProgram_exactCalls s z cache 1 a g.1).bind _
      (fun r₀ => (approxMixedPairProgram_exactCalls s z cache v a g.2).map _)

theorem run_approxMixedPairProgram (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ) (g : E) :
    run score (approxMixedPairProgram s z cache v a g) =
      (((approxMixedEvaluation s z cache v a g).evaluate score,
        (approxMixedEvaluation s z cache v a (-g)).evaluate score),
       [scoreEvent score (approxMixedEvaluation s z cache v a g),
        scoreEvent score (approxMixedEvaluation s z cache v a (-g))]) := by
  simp only [approxMixedPairProgram, run_bind, run_normalizedAsk, run_map]
  rfl

/-- The returned components are those of `Tests.approximateMixedTimeComponent`. -/
theorem approxMixedComponentOfReplies_eq (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E) :
    approxMixedComponentOfReplies z cache v a g
      ((approxMixedEvaluation s z cache v a g).evaluate score,
        (approxMixedEvaluation s z cache v a (-g)).evaluate score) =
      Tests.approximateMixedTimeComponent (Oracle.normalizedField score) s z cache v a g := rfl

/-- The interpreted mixed-time statistic is the existing `Tests.approximateMixedTimeStatistic`
for the normalized field of the score; the four raw events are in source order. -/
theorem run_approxMixedProgram_statistic (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    (run score (approxMixedProgram s z cache v a g)).1.statistic =
      Tests.approximateMixedTimeStatistic (Oracle.normalizedField score) s z cache v a g := by
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram]
  rfl

theorem run_approxMixedProgram_components (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    (run score (approxMixedProgram s z cache v a g)).1.F₀ =
        Tests.approximateMixedTimeComponent (Oracle.normalizedField score) s z cache 1 a g.1 ∧
      (run score (approxMixedProgram s z cache v a g)).1.F₁ =
        Tests.approximateMixedTimeComponent (Oracle.normalizedField score) s z cache v a g.2 := by
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram]
  exact ⟨rfl, rfl⟩

theorem run_approxMixedProgram_events (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    (run score (approxMixedProgram s z cache v a g)).2 =
      [scoreEvent score (approxMixedEvaluation s z cache 1 a g.1),
       scoreEvent score (approxMixedEvaluation s z cache 1 a (-g.1)),
       scoreEvent score (approxMixedEvaluation s z cache v a g.2),
       scoreEvent score (approxMixedEvaluation s z cache v a (-g.2))] := by
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram]
  rfl

theorem approxMixed_evaluations_eq_trace (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    (run score (approxMixedProgram s z cache v a g)).1.evaluations =
      (run score (approxMixedProgram s z cache v a g)).2.map Prod.fst := by
  rw [run_approxMixedProgram_events]
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram]
  rfl

/-- Soundness of the mixed-time record: all four stored queries are the actual query points, at the
times `s + log v_j^+`, with the shared cache as anchor, and the stored replies are the returned
normalized values. -/
theorem run_approxMixedProgram_replies (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    (run score (approxMixedProgram s z cache v a g)).1.replies₀ =
        ((approxMixedEvaluation s z cache 1 a g.1).evaluate score,
          (approxMixedEvaluation s z cache 1 a (-g.1)).evaluate score) ∧
      (run score (approxMixedProgram s z cache v a g)).1.replies₁ =
        ((approxMixedEvaluation s z cache v a g.2).evaluate score,
          (approxMixedEvaluation s z cache v a (-g.2)).evaluate score) := by
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram, and_self]

/-! ### Mean displacement and equal-time statistics -/

/-- The mean displacement statistic `|e^{s-u₊} m̂^est(Z^E(u₊)) - m̂_s^cache|` from the stored
Euler look-ahead estimate (computed once, with the draws `g` and the precision `a`), at the scale
factor `v = e^{3h}`. -/
def approxMeanDisplacement (v : ℝ) (cache : E) (euler : ApproxEstimateRecord ι) : ℝ :=
  ‖v⁻¹ • euler.run.value - cache‖

/-- The statistic is the existing `Tests.meanDisplacementStatistic` on the interpreted estimate. -/
theorem approxMeanDisplacement_eq (score : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) :
    approxMeanDisplacement v cache
        ⟨s + Real.log v, Tests.cachedEulerPoint z cache v, g,
          Oracle.runEstimate .coarse (Oracle.normalizedField score) (s + Real.log v) a
            (Tests.cachedEulerPoint z cache v) g.1 g.2⟩ =
      Tests.meanDisplacementStatistic (Oracle.normalizedField score) s z cache v a g := rfl

/-- The equal-time statistic `(x^aux - Z^E(u₊)) · (m̂^est(x^aux) - m̂^est(Z^E(u₊)))` from the stored
Euler estimate and the estimate at the auxiliary point. -/
def approxEqualTime (xAux zE : E) (aux euler : ApproxEstimateRecord ι) : ℝ :=
  Tests.equalTimeEstimateStatistic xAux zE aux.run.value euler.run.value

/-- With the coarse estimate at the auxiliary point, the statistic is the stored-Euler equal-time
statistic of `Tests.storedEulerEqualTimeStatistic` (history-free form). -/
theorem approxEqualTime_eq (score : ℝ → E → E) (u a : ℝ) (xAux zE mEuler : E) (g : E × E) :
    Tests.equalTimeEstimateStatistic xAux zE
        (Oracle.runEstimate .coarse (Oracle.normalizedField score) u a xAux g.1 g.2).value mEuler =
      Tests.equalTimeEstimateStatistic xAux zE
        (Oracle.coarseEstimate (Oracle.normalizedField score) u a xAux g.1 g.2) mEuler := rfl

end SqrtDiffusion.Algorithm.Execution
