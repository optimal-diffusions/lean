import SqrtDiffusion.Algorithm.Execution.CoarsePrefixDecisions

/-! # Actual reached false decisions embed into the proved T5 overestimate -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def prefixF0 (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z : E) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z))

def prefixF1 (prior : Measure E) [IsProbabilityMeasure prior] (s h : ℝ) (z : E) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
    (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))))

/-- Defined from the actual executed output, never a supplied error certificate. -/
def coarsePrefixFalseEvent (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ) : Set ((Fin N → E) × (Fin N → E)) :=
  {g | FalseReached L ell (prefixF0 prior s z) (prefixF1 prior s h z)
    (Tests.exactMixedTimeJeffreys prior s z (Real.exp (3 * h)))
    (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell N g.1 g.2)).1}

theorem coarsePrefixFalseEvent_subset (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ) :
    coarsePrefixFalseEvent prior s h z δ L ell N ⊆
      Tests.exactMixedTimeOrderedFalseDecision prior s z (Real.exp (3 * h)) δ L ell N := by
  intro g hg
  obtain ⟨h0, h1, hm⟩ := prefix_flags (exactVarianceScore prior) s h z δ L ell N g.1 g.2
  simp only [prefixBaseline_exact, prefixLookahead_exact] at h0 h1 hm
  have hmix : prefixMixed (exactVarianceScore prior) s h z δ N g.1 g.2 =
      Tests.exactMixedTimeStoredStatistic prior s z (Real.exp (3 * h)) δ N g := by
    simp only [prefixMixed, prefixBaseline_exact, prefixLookahead_exact, Tests.exactMixedTimeStoredStatistic]
  rw [hmix] at hm
  change FalseReached _ _ _ _ _ _ at hg
  unfold FalseReached at hg
  unfold Tests.exactMixedTimeOrderedFalseDecision Tests.falseDecision Tests.acceptance
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, one_mul]
  change (((_ ∧ 3 * L < prefixF0 prior s z) ∨ (_ ∧ prefixF0 prior s z ≤ 1 / 4 * L)) ∨
    ((_ ∧ 3 * L < prefixF1 prior s h z) ∨ (_ ∧ prefixF1 prior s h z ≤ 1 / 4 * L))) ∨ _
  rcases hg with (hs | hc) | ⟨hs, hl | hl⟩ | ⟨hl, hh | hh⟩
  · exact Or.inl (Or.inl (Or.inl ⟨h0.mp hs.1, hs.2⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨lt_of_not_ge (fun a => by
      have := h0.mpr a; simp_all), by linarith [hc.2]⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨(h1.mp hl.1).2, hl.2⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨lt_of_not_ge (fun a => by
      have := h1.mpr ⟨h0.mp hs, a⟩; simp_all), by linarith [hl.2]⟩))
  · exact Or.inr ⟨h1.mp hl, Or.inl ⟨(hm.mp hh.1).2.2, hh.2⟩⟩
  · exact Or.inr ⟨h1.mp hl, Or.inr ⟨lt_of_not_ge (fun a => by
      have := hm.mpr ⟨(h1.mp hl).1, (h1.mp hl).2, a⟩; simp_all), by linarith [hh.2]⟩⟩

/-- Outside the actual reached event, readiness certifies precisely these three tested quantities. -/
theorem coarsePrefix_soundness (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ) (g : (Fin N → E) × (Fin N → E))
    (hg : g ∉ coarsePrefixFalseEvent prior s h z δ L ell N)
    (hr : (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell N g.1 g.2)).1.isReady = true) :
    prefixF0 prior s z ≤ 3 * L ∧ prefixF1 prior s h z ≤ 3 * L ∧
      Tests.exactMixedTimeJeffreys prior s z (Real.exp (3 * h)) ≤ 2 * ell :=
  falseReached_soundness _ _ _ _ _ _ hg hr

theorem coarsePrefix_completeness (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ) (g : (Fin N → E) × (Fin N → E))
    (hg : g ∉ coarsePrefixFalseEvent prior s h z δ L ell N)
    (h0 : prefixF0 prior s z ≤ L / 4) (h1 : prefixF1 prior s h z ≤ L / 4)
    (hD : Tests.exactMixedTimeJeffreys prior s z (Real.exp (3 * h)) ≤ ell / 2) :
    (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell N g.1 g.2)).1.isReady = true :=
  falseReached_completeness _ _ _ _ _ _ hg h0 h1 hD

end SqrtDiffusion.Algorithm.Execution
