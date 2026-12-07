import SqrtDiffusion.Algorithm.Execution.CoarsePrefixMeasurable
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore

/-! # Reached test decisions are read from actual returned tags -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def prefixMixed (score : ℝ → E → E) (s h : ℝ) (z : E) (δ : ℝ)
    (N : ℕ) (g0 g1 : Fin N → E) : ℝ :=
  (Tests.runExactMixedTimeStored z (Real.exp (3 * h))
    (prefixBaseline score s z δ N g0) (prefixLookahead score s h z δ N g1)).statistic

theorem prefix_flags (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    let r := (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).1
    let S0 := (prefixBaseline score s z δ N g0).momentStatistic
    let S1 := (prefixLookahead score s h z δ N g1).momentStatistic
    let M := prefixMixed score s h z δ N g0 g1
    (r.startPassed = true ↔ S0 ≤ L) ∧
      (r.lookaheadPassed = true ↔ S0 ≤ L ∧ S1 ≤ L) ∧
      (r.isReady = true ↔ S0 ≤ L ∧ S1 ≤ L ∧ M ≤ ell) := by
  dsimp only
  rw [run_coarsePrefixProgram]
  by_cases h0 : (prefixBaseline score s z δ N g0).momentStatistic ≤ L
  · rw [ite_eq_left h0]
    by_cases h1 : (prefixLookahead score s h z δ N g1).momentStatistic ≤ L
    · by_cases hm : (Tests.runExactMixedTimeStored z (Real.exp (3 * h))
          (prefixBaseline score s z δ N g0) (prefixLookahead score s h z δ N g1)).statistic ≤ ell <;>
        simp [finishCoarsePrefix, h0, h1, prefixMixed, hm,
          CoarsePrefixResult.startPassed, CoarsePrefixResult.lookaheadPassed, CoarsePrefixResult.isReady]
    · simp [finishCoarsePrefix, h0, h1, CoarsePrefixResult.startPassed,
        CoarsePrefixResult.lookaheadPassed, CoarsePrefixResult.isReady]
  · simp [h0, CoarsePrefixResult.startPassed, CoarsePrefixResult.lookaheadPassed, CoarsePrefixResult.isReady]

/-- Only tests reached by the returned tag may be exceptional. No statistic is a certificate field. -/
def FalseReached {N : ℕ} (L ell F0 F1 D : ℝ) (r : CoarsePrefixResult N ι) : Prop :=
  ((r.startPassed = true ∧ 3 * L < F0) ∨ (r.startPassed = false ∧ F0 ≤ L / 4)) ∨
    (r.startPassed = true ∧
      ((r.lookaheadPassed = true ∧ 3 * L < F1) ∨ (r.lookaheadPassed = false ∧ F1 ≤ L / 4))) ∨
    (r.lookaheadPassed = true ∧
      ((r.isReady = true ∧ 2 * ell < D) ∨ (r.isReady = false ∧ D ≤ ell / 2)))

omit [Fintype ι] in
theorem falseReached_soundness {N : ℕ} (L ell F0 F1 D : ℝ) (r : CoarsePrefixResult N ι)
    (hgood : ¬FalseReached L ell F0 F1 D r) (hready : r.isReady = true) :
    F0 ≤ 3 * L ∧ F1 ≤ 3 * L ∧ D ≤ 2 * ell := by
  have hs : r.startPassed = true := by cases r <;> simp_all [CoarsePrefixResult.isReady, CoarsePrefixResult.startPassed]
  have hl : r.lookaheadPassed = true := by cases r <;> simp_all [CoarsePrefixResult.isReady, CoarsePrefixResult.lookaheadPassed]
  constructor
  · by_contra h; exact hgood (Or.inl (Or.inl ⟨hs, lt_of_not_ge h⟩))
  constructor
  · by_contra h; exact hgood (Or.inr (Or.inl ⟨hs, Or.inl ⟨hl, lt_of_not_ge h⟩⟩))
  · by_contra h; exact hgood (Or.inr (Or.inr ⟨hl, Or.inl ⟨hready, lt_of_not_ge h⟩⟩))

omit [Fintype ι] in
theorem falseReached_completeness {N : ℕ} (L ell F0 F1 D : ℝ) (r : CoarsePrefixResult N ι)
    (hgood : ¬FalseReached L ell F0 F1 D r) (h0 : F0 ≤ L / 4) (h1 : F1 ≤ L / 4)
    (hD : D ≤ ell / 2) : r.isReady = true := by
  have hs : r.startPassed = true := by
    cases hb : r.startPassed
    · exact False.elim (hgood (Or.inl (Or.inr ⟨hb, h0⟩)))
    · rfl
  have hl : r.lookaheadPassed = true := by
    cases hb : r.lookaheadPassed
    · exact False.elim (hgood (Or.inr (Or.inl ⟨hs, Or.inr ⟨hb, h1⟩⟩)))
    · rfl
  cases hb : r.isReady
  · exact False.elim (hgood (Or.inr (Or.inr ⟨hl, Or.inr ⟨hb, hD⟩⟩)))
  · rfl

omit [Fintype ι] in
theorem measurableSet_falseReached {α : Type v} [MeasurableSpace α] {N : ℕ}
    (L ell F0 F1 D : α → ℝ) (r : α → CoarsePrefixResult N ι)
    (hL : Measurable L) (he : Measurable ell) (h0 : Measurable F0) (h1 : Measurable F1)
    (hD : Measurable D) (hr : Measurable r) :
    MeasurableSet {a | FalseReached (L a) (ell a) (F0 a) (F1 a) (D a) (r a)} := by
  have hs := measurable_startPassed.comp hr
  have hl := measurable_lookaheadPassed.comp hr
  have hh := measurable_prefixIsReady.comp hr
  exact (((measurableSet_eq_fun hs measurable_const).inter (measurableSet_lt (hL.const_mul 3) h0)).union
    ((measurableSet_eq_fun hs measurable_const).inter (measurableSet_le h0 (hL.div_const 4)))).union
    (((measurableSet_eq_fun hs measurable_const).inter
      (((measurableSet_eq_fun hl measurable_const).inter (measurableSet_lt (hL.const_mul 3) h1)).union
        ((measurableSet_eq_fun hl measurable_const).inter (measurableSet_le h1 (hL.div_const 4))))).union
      ((measurableSet_eq_fun hl measurable_const).inter
        (((measurableSet_eq_fun hh measurable_const).inter (measurableSet_lt (he.const_mul 2) hD)).union
          ((measurableSet_eq_fun hh measurable_const).inter (measurableSet_le hD (he.div_const 2))))))

end SqrtDiffusion.Algorithm.Execution
