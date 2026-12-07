import SqrtDiffusion.Algorithm.Execution.CoarsePrefixLaw

/-! # T5 probability bound transferred to decisions actually reached by execution -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v
variable {ι : Type u} [Fintype ι] {H : Type v} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

omit [MeasurableSpace H] in
/-- T5's event is an overestimate: no unreachable look-ahead decision is added to ours. -/
theorem coarsePrefixHistoryFalseEvent_subset (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ) :
    coarsePrefixHistoryFalseEvent prior s h z δ L ell N ⊆
      Tests.exactMixedTimeHistoryOrderedFalseDecision prior s z h δ L ell N :=
  fun q hq => coarsePrefixFalseEvent_subset prior (s q.1) (h q.1) (z q.1) (δ q.1) (L q.1) (ell q.1) N hq

theorem coarsePrefixHistoryFalseEvent_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ) (hN : 0 < N)
    (hs : Measurable s) (hh : Measurable h) (hz : Measurable z)
    (hδ : Measurable δ) (hL : Measurable L) (hell : Measurable ell)
    (hhpos : ∀ᵐ k ∂μ, 0 ≤ h k) (hupper : ∀ᵐ k ∂μ, 3 * h k ≤ Real.log 2)
    (hδpos : ∀ᵐ k ∂μ, 0 < δ k) (hδone : ∀ᵐ k ∂μ, δ k ≤ 1)
    (hδL : ∀ᵐ k ∂μ, δ k ≤ L k) (hellpos : ∀ᵐ k ∂μ, 0 < ell k)
    (hmargin : ∀ᵐ k ∂μ, 220 * h k * L k ≤ ell k / 2) :
    (μ.prod (prefixSeedLaw N)) (coarsePrefixHistoryFalseEvent prior s h z δ L ell N) ≤
      μ univ * ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) := by
  exact (measure_mono (coarsePrefixHistoryFalseEvent_subset prior s h z δ L ell N)).trans
    (Tests.exactMixedTimeHistoryOrderedFalseDecision_probability_le μ prior hprior hm s z h δ L ell N hN
      hs hz hh hδ hL hell hhpos hupper hδpos hδone hδL hellpos hmargin)

omit [MeasurableSpace H] in
theorem coarsePrefixFalseEvent_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ) (hN : 0 < N)
    (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hδL : δ ≤ L) (hell : 0 < ell) (hmargin : 220 * h * L ≤ ell / 2) :
    prefixSeedLaw N (coarsePrefixFalseEvent prior s h z δ L ell N) ≤
      ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) :=
  (measure_mono (coarsePrefixFalseEvent_subset prior s h z δ L ell N)).trans
    (Tests.exactMixedTimeOrderedFalseDecision_probability_le prior hprior hm s z h δ L ell
      hh hupper hδ hδone hδL hell hmargin N hN)

theorem measurable_prefixHistory_count (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) (s h : H → ℝ) (z : H → E)
    (δ L ell : H → ℝ) (N : ℕ) (hs : Measurable s) (hh : Measurable h)
    (hz : Measurable z) (hδ : Measurable δ) (hL : Measurable L) (hell : Measurable ell) :
    Measurable (fun q => (prefixHistoryRun score s h z δ L ell N q).2.length) := by
  have hr := measurable_prefixHistoryRun score hscore s h z δ L ell N hs hh hz hδ hL hell
  have hc := measurable_prefixQueryCount.comp hr.fst
  simpa only [prefixHistoryRun, coarsePrefix_run_count, Function.comp_def] using hc

end SqrtDiffusion.Algorithm.Execution
