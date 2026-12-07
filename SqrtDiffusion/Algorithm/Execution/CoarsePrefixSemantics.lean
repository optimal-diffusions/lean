import SqrtDiffusion.Algorithm.Execution.CoarsePrefixProgram

/-! # Complete interpreter equation and actual prefix trace -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Proof denotation of the already executed baseline, not another oracle call. -/
def prefixBaseline (score : ℝ → E → E) (s : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g0 : Fin N → E) : Tests.ExactMomentRun (ι := ι) N :=
  Tests.runExactMomentCached (Oracle.normalizedField score) s 1 z
    (Oracle.normalizedField score s z) (Oracle.normalizedField score s z) δ N g0

def prefixEuler (score : ℝ → E → E) (s h : ℝ) (z : E) : E :=
  Predictor.directEulerCurve s z (Oracle.normalizedField score s z) (s + 3 * h)

/-- Counterfactual denotation used only to state the reached branch's equality. -/
def prefixLookahead (score : ℝ → E → E) (s h : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g1 : Fin N → E) : Tests.ExactMomentRun (ι := ι) N :=
  Tests.runExactMoment (Oracle.normalizedField score) (s + 3 * h) (Real.exp (3 * h))
    (prefixEuler score s h z) (Oracle.normalizedField score s z) δ N g1

def baselineEvents (score : ℝ → E → E) (s : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g0 : Fin N → E) : List (ScoreEvent ι) :=
  scoreEvent score ⟨s, z⟩ :: momentProbeEvents score s z δ N g0

def lookaheadEvents (score : ℝ → E → E) (s h : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g1 : Fin N → E) : List (ScoreEvent ι) :=
  scoreEvent score ⟨s + 3 * h, prefixEuler score s h z⟩ ::
    momentProbeEvents score (s + 3 * h) (prefixEuler score s h z) δ N g1

theorem run_coarsePrefixProgram (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    run score (coarsePrefixProgram s h z δ L ell N g0 g1) =
      if (prefixBaseline score s z δ N g0).momentStatistic ≤ L then
        (finishCoarsePrefix z (Oracle.normalizedField score s z) (Real.exp (3 * h)) L ell
          (prefixBaseline score s z δ N g0) (prefixLookahead score s h z δ N g1),
         baselineEvents score s z δ N g0 ++ lookaheadEvents score s h z δ N g1)
      else (.startRejected (Oracle.normalizedField score s z) (prefixBaseline score s z δ N g0),
         baselineEvents score s z δ N g0) := by
  simp only [coarsePrefixProgram, run_bind, run_normalizedAsk, run_cachedMomentProgram]
  change ((run score (afterBaselineProgram s h z (Oracle.normalizedField score s z) δ L ell N g1
    (prefixBaseline score s z δ N g0))).1,
    baselineEvents score s z δ N g0 ++
      (run score (afterBaselineProgram s h z (Oracle.normalizedField score s z) δ L ell N g1
        (prefixBaseline score s z δ N g0))).2) = _
  by_cases hb : (prefixBaseline score s z δ N g0).momentStatistic ≤ L
  · simp only [afterBaselineProgram, hb, reduceIte, run_map, run_momentProgram]
    rfl
  · simp only [afterBaselineProgram, hb, reduceIte, run, List.append_nil]


theorem prefix_startPassed (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).1.startPassed =
      decide ((prefixBaseline score s z δ N g0).momentStatistic ≤ L) := by
  rw [run_coarsePrefixProgram]
  split
  · simp [finishCoarsePrefix_startPassed, *]
  · simp [CoarsePrefixResult.startPassed, *]

theorem first_rejection_no_suffix (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E)
    (hb : L < (prefixBaseline score s z δ N g0).momentStatistic) :
    run score (coarsePrefixProgram s h z δ L ell N g0 g1) =
      (.startRejected (Oracle.normalizedField score s z) (prefixBaseline score s z δ N g0),
        baselineEvents score s z δ N g0) := by
  rw [run_coarsePrefixProgram, ite_eq_right (not_le.mpr hb)]

theorem first_rejection_ignores_second_array (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 g1' : Fin N → E)
    (hb : L < (prefixBaseline score s z δ N g0).momentStatistic) :
    run score (coarsePrefixProgram s h z δ L ell N g0 g1) =
      run score (coarsePrefixProgram s h z δ L ell N g0 g1') := by
  rw [first_rejection_no_suffix _ _ _ _ _ _ _ _ _ _ hb,
    first_rejection_no_suffix _ _ _ _ _ _ _ _ _ _ hb]

theorem baselineEvents_length (score : ℝ → E → E) (s : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g0 : Fin N → E) : (baselineEvents score s z δ N g0).length = 1 + N := by
  simp [baselineEvents, momentProbeEvents, Nat.add_comm]

theorem lookaheadEvents_length (score : ℝ → E → E) (s h : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g1 : Fin N → E) : (lookaheadEvents score s h z δ N g1).length = 1 + N := by
  simp [lookaheadEvents, momentProbeEvents, Nat.add_comm]

end SqrtDiffusion.Algorithm.Execution
