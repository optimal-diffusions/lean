import SqrtDiffusion.Algorithm.Execution.EulerNominalCertificates

/-! # Full actual coarse-prefix records and the stored Euler look-ahead

The original history, complete result and ordered raw trace are all retained.
The look-ahead is executed after baseline acceptance, even if its own test fails. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- The baseline payload is present in every actual prefix result. -/
def prefixBaselineData : CoarsePrefixResult J ι → Tests.ExactMomentRun (ι := ι) J
  | .startRejected _ r0 => r0
  | .lookaheadRejected _ r0 _ => r0
  | .mixedRejected _ r0 _ _ => r0
  | .ready _ r0 _ _ => r0

omit [Fintype ι] in
theorem measurable_prefixBaselineData : Measurable (prefixBaselineData (J := J) (ι := ι)) := by
  have hd : Measurable (fun p : PrefixData J ι => match p with
      | .inl x => x.2 | .inr (.inl x) => x.2.1
      | .inr (.inr (.inl x)) => x.2.1 | .inr (.inr (.inr x)) => x.2.1) :=
    measurable_snd.sumElim (measurable_snd.fst.sumElim
      (measurable_snd.fst.sumElim measurable_snd.fst))
  convert hd.comp (comap_measurable (prefixDataEquiv J (ι := ι))) using 1
  funext r
  cases r <;> rfl

theorem finishCoarsePrefix_baseline (z m : EuclideanSpace ℝ ι) (v L ell : ℝ)
    (r0 r1 : Tests.ExactMomentRun (ι := ι) J) :
    prefixBaselineData (finishCoarsePrefix z m v L ell r0 r1) = r0 := by
  unfold finishCoarsePrefix
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem run_coarsePrefix_baseline (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s h : ℝ) (z : EuclideanSpace ℝ ι) (eps L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι) :
    prefixBaselineData (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).1 =
      prefixBaseline score s z eps J g0 := by
  rw [run_coarsePrefixProgram]
  split
  · exact finishCoarsePrefix_baseline _ _ _ _ _ _ _
  · rfl

theorem run_coarsePrefix_lookahead_event (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s h : ℝ) (z : EuclideanSpace ℝ ι) (eps L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
    (hp : (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).1.startPassed = true) :
    (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).2[J + 1]? =
      some (scoreEvent score ⟨s + 3 * h, prefixEuler score s h z⟩) := by
  rw [prefix_startPassed] at hp
  have hb := of_decide_eq_true hp
  rw [run_coarsePrefixProgram, ite_eq_left hb]
  simp [baselineEvents_length, lookaheadEvents, Nat.add_comm]

abbrev EulerPrefixRecord (H : Type*) (J : ℕ) (ι : Type*) :=
  H × CoarsePrefixResult J ι × List (ScoreEvent ι)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {H : Type*} [MeasurableSpace H]

/-- Full original history paired with the literal interpreter output and trace. -/
def eulerPrefixRecord (s h eps L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (w : H) : EulerPrefixRecord H J ι :=
  (w, run (exactVarianceScore prior) (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w)))

theorem measurable_eulerPrefixRecord (s h eps L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) :
    Measurable (eulerPrefixRecord prior s h eps L ell z g0 g1) := by
  exact measurable_id.prodMk (measurable_coarsePrefix_run (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) (fun _ => s) (fun _ => h) (fun _ => eps)
    (fun _ => L) (fun _ => ell) z J g0 g1 measurable_const measurable_const measurable_const
    measurable_const measurable_const hz h0 h1)

/-- Read the already stored cache. The flag, not this total function, records execution. -/
def prefixStoredEuler (s h : ℝ) (z : H → EuclideanSpace ℝ ι)
    (r : EulerPrefixRecord H J ι) : EuclideanSpace ℝ ι :=
  Predictor.directEulerCurve s (z r.1) r.2.1.cache (s + 3 * h)

theorem measurable_prefixStoredEuler (s h : ℝ) (z : H → EuclideanSpace ℝ ι) (hz : Measurable z) :
    Measurable (prefixStoredEuler (J := J) s h z) := by
  unfold prefixStoredEuler Predictor.directEulerCurve
  exact (hz.comp measurable_fst).add
    ((measurable_const (a := Real.exp ((s + 3 * h) - s) - 1)).smul
      (measurable_coarsePrefixCache.comp measurable_snd.fst))

omit [MeasurableSpace H] in
theorem prefixStoredEuler_record (s h eps L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (w : H) :
    prefixStoredEuler s h z (eulerPrefixRecord prior s h eps L ell z g0 g1 w) =
      prefixEuler (exactVarianceScore prior) s h (z w) := by
  simp only [prefixStoredEuler, eulerPrefixRecord, run_coarsePrefix_cache, prefixEuler]

theorem prefixEuler_eq_eulerMap (s h : ℝ) (z : EuclideanSpace ℝ ι) :
    prefixEuler (exactVarianceScore prior) s h z = Posterior.eulerMap prior s (3 * h) z := by
  rw [prefixEuler_exact]
  rfl

omit [MeasurableSpace H] in
theorem eulerPrefixRecord_lookahead_event (s h eps L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (w : H)
    (hp : (eulerPrefixRecord prior s h eps L ell z g0 g1 w).2.1.startPassed = true) :
    (eulerPrefixRecord prior s h eps L ell z g0 g1 w).2.2[J + 1]? =
      some (scoreEvent (exactVarianceScore prior)
        ⟨s + 3 * h, prefixStoredEuler s h z (eulerPrefixRecord prior s h eps L ell z g0 g1 w)⟩) := by
  rw [prefixStoredEuler_record]
  exact run_coarsePrefix_lookahead_event _ _ _ _ _ _ _ _ _ hp

omit [MeasurableSpace H] in
theorem eulerPrefixRecord_recover (s h eps L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (w : H) :
    (eulerPrefixRecord prior s h eps L ell z g0 g1 w).1 = w := rfl

end SqrtDiffusion.Algorithm.Execution
