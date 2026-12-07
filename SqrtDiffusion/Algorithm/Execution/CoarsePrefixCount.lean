import SqrtDiffusion.Algorithm.Execution.CoarsePrefixSemantics

/-! # Tight output-dependent count for every raw reply path -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem afterBaseline_replies (s h : ℝ) (z cache : E) (δ L ell : ℝ)
    (N : ℕ) (g1 : Fin N → E) (r0 : Tests.ExactMomentRun (ι := ι) N)
    (out : CoarsePrefixResult N ι) (trace : List (ScoreEvent ι))
    (hr : Replies (afterBaselineProgram s h z cache δ L ell N g1 r0) out trace) :
    trace.length = (if r0.momentStatistic ≤ L then N + 1 else 0) ∧
      out.startPassed = decide (r0.momentStatistic ≤ L) := by
  by_cases hb : r0.momentStatistic ≤ L
  · simp only [afterBaselineProgram, hb, reduceIte] at hr
    obtain ⟨r1, hm, rfl⟩ := (replies_map_iff _ _ _ _).mp hr
    exact ⟨by simpa only [hb, reduceIte] using (momentProgram_exactCalls _ _ _ _ _ _ _).replies_length hm,
      by simp [finishCoarsePrefix_startPassed, hb]⟩
  · simp only [afterBaselineProgram, hb, reduceIte] at hr
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp [CoarsePrefixResult.startPassed, hb]

theorem coarsePrefix_replies_count (s h : ℝ) (z : E) (δ L ell : ℝ)
    (N : ℕ) (g0 g1 : Fin N → E) (out : CoarsePrefixResult N ι)
    (trace : List (ScoreEvent ι))
    (hr : Replies (coarsePrefixProgram s h z δ L ell N g0 g1) out trace) :
    trace.length = out.queryCount := by
  obtain ⟨cache, t₀, t₁, h₀, h₁, he⟩ := (replies_bind_iff _ _ _ _).mp hr
  obtain ⟨r0, t₂, t₃, h₂, h₃, he'⟩ := (replies_bind_iff _ _ _ _).mp h₁
  have hc := (normalizedAsk_exactCalls (⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι))).replies_length h₀
  have hm := (cachedMomentProgram_exactCalls s 1 z cache cache δ N g0).replies_length h₂
  obtain ⟨ha, hp⟩ := afterBaseline_replies s h z cache δ L ell N g1 r0 out t₃ h₃
  rw [he, he', List.length_append, List.length_append, hc, hm, ha,
    CoarsePrefixResult.queryCount, hp]
  by_cases hb : r0.momentStatistic ≤ L <;> simp [hb]
  omega

theorem coarsePrefix_run_count (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).2.length =
      (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).1.queryCount :=
  coarsePrefix_replies_count _ _ _ _ _ _ _ _ _ _ _ (run_replies _ _)

theorem coarsePrefix_run_count_cases (score : ℝ → E → E) (s h : ℝ) (z : E)
    (δ L ell : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    (run score (coarsePrefixProgram s h z δ L ell N g0 g1)).2.length =
      if (prefixBaseline score s z δ N g0).momentStatistic ≤ L then 2 + 2 * N else 1 + N := by
  rw [coarsePrefix_run_count, CoarsePrefixResult.queryCount, prefix_startPassed]
  simp

theorem coarsePrefix_prefix_bound (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ)
    (g0 g1 : Fin N → E) (trace : List (ScoreEvent ι)) (tail : ScoreProgram ι (CoarsePrefixResult N ι))
    (hp : Prefix (coarsePrefixProgram s h z δ L ell N g0 g1) trace tail) :
    trace.length ≤ 2 + 2 * N :=
  (coarsePrefixProgram_atMost _ _ _ _ _ _ _ _ _).prefix_length_le hp

theorem coarsePrefix_prefix_return (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ)
    (g0 g1 : Fin N → E) (trace : List (ScoreEvent ι)) (tail : ScoreProgram ι (CoarsePrefixResult N ι))
    (hp : Prefix (coarsePrefixProgram s h z δ L ell N g0 g1) trace tail)
    (hc : trace.length = 2 + 2 * N) : ∃ out, tail = .done out :=
  (coarsePrefixProgram_atMost _ _ _ _ _ _ _ _ _).prefix_done hp hc

end SqrtDiffusion.Algorithm.Execution
