import SqrtDiffusion.Algorithm.Execution.CoarsePrefixFalseEvent

/-! # Actual prefix output laws under original independent Gaussian probe arrays -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Set
open scoped ENNReal
universe u v
variable {ι : Type u} [Fintype ι] {H : Type v} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

abbrev PrefixSeed (N : ℕ) (ι : Type u) :=
  (Fin N → EuclideanSpace ℝ ι) × (Fin N → EuclideanSpace ℝ ι)

def prefixSeedLaw (N : ℕ) : Measure (PrefixSeed N ι) :=
  (Measure.pi (fun _ : Fin N => stdGaussian E)).prod (Measure.pi (fun _ : Fin N => stdGaussian E))

instance prefixSeedLaw_probability (N : ℕ) : IsProbabilityMeasure (prefixSeedLaw (ι := ι) N) := by
  unfold prefixSeedLaw
  infer_instance

/-- The second seed array is present in the product space but is not used on first rejection. -/
def prefixHistoryRun (score : ℝ → E → E) (s h : H → ℝ) (z : H → E)
    (δ L ell : H → ℝ) (N : ℕ) (q : H × PrefixSeed N ι) :
    CoarsePrefixResult N ι × List (ScoreEvent ι) :=
  run score (coarsePrefixProgram (s q.1) (h q.1) (z q.1) (δ q.1) (L q.1) (ell q.1) N q.2.1 q.2.2)

theorem measurable_prefixHistoryRun (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) (s h : H → ℝ) (z : H → E)
    (δ L ell : H → ℝ) (N : ℕ) (hs : Measurable s) (hh : Measurable h)
    (hz : Measurable z) (hδ : Measurable δ) (hL : Measurable L) (hell : Measurable ell) :
    Measurable (prefixHistoryRun score s h z δ L ell N) :=
  measurable_coarsePrefix_run score hscore _ _ _ _ _ _ N _ _
    (hs.comp measurable_fst) (hh.comp measurable_fst) (hδ.comp measurable_fst)
    (hL.comp measurable_fst) (hell.comp measurable_fst) (hz.comp measurable_fst)
    measurable_snd.fst measurable_snd.snd

def coarsePrefixOutputLaw (μ : Measure H) (score : ℝ → E → E) (s h : H → ℝ) (z : H → E)
    (δ L ell : H → ℝ) (N : ℕ) : Measure (CoarsePrefixResult N ι × List (ScoreEvent ι)) :=
  (μ.prod (prefixSeedLaw N)).map (prefixHistoryRun score s h z δ L ell N)

instance coarsePrefixOutputLaw_finite (μ : Measure H) [IsFiniteMeasure μ]
    (score : ℝ → E → E) (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ) :
    IsFiniteMeasure (coarsePrefixOutputLaw μ score s h z δ L ell N) := by
  unfold coarsePrefixOutputLaw
  infer_instance

instance coarsePrefixOutputLaw_probability (μ : Measure H) [IsProbabilityMeasure μ]
    (score : ℝ → E → E) (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ) :
    IsProbabilityMeasure (coarsePrefixOutputLaw μ score s h z δ L ell N) := by
  unfold coarsePrefixOutputLaw
  infer_instance

/-- Measurability discharges map's validity rather than relying on its off-contract fallback. -/
theorem coarsePrefixOutputLaw_apply (μ : Measure H) (score : ℝ → E → E)
    (hscore : Measurable (Function.uncurry score)) (s h : H → ℝ) (z : H → E)
    (δ L ell : H → ℝ) (N : ℕ) (hs : Measurable s) (hh : Measurable h)
    (hz : Measurable z) (hδ : Measurable δ) (hL : Measurable L) (hell : Measurable ell)
    (A : Set (CoarsePrefixResult N ι × List (ScoreEvent ι))) (hA : MeasurableSet A) :
    coarsePrefixOutputLaw μ score s h z δ L ell N A =
      (μ.prod (prefixSeedLaw N)) ((prefixHistoryRun score s h z δ L ell N) ⁻¹' A) :=
  Measure.map_apply (measurable_prefixHistoryRun score hscore s h z δ L ell N hs hh hz hδ hL hell) hA

def coarsePrefixHistoryFalseEvent (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ) : Set (H × PrefixSeed N ι) :=
  {q | q.2 ∈ coarsePrefixFalseEvent prior (s q.1) (h q.1) (z q.1) (δ q.1) (L q.1) (ell q.1) N}

theorem measurableSet_coarsePrefixHistoryFalseEvent (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : H → ℝ) (z : H → E) (δ L ell : H → ℝ) (N : ℕ)
    (hs : Measurable s) (hh : Measurable h) (hz : Measurable z)
    (hδ : Measurable δ) (hL : Measurable L) (hell : Measurable ell) :
    MeasurableSet (coarsePrefixHistoryFalseEvent prior s h z δ L ell N) := by
  have hv := (hh.const_mul 3).exp
  have hF0 := (Tests.measurable_historyTestedFrobeniusSq prior s (fun _ => 1) z z
    hs measurable_const hz hz).sqrt
  have hx := Tests.measurable_historyExactEulerPoint prior s _ z hs hv hz
  have hF1 := (Tests.measurable_historyTestedFrobeniusSq prior s _ z _ hs hv hz hx).sqrt
  have hD := Tests.measurable_historyExactMixedTimeJeffreys prior s _ z hs hv hz
    (fun _ => Real.exp_pos _)
  exact measurableSet_falseReached _ _ _ _ _ _
    (hL.comp measurable_fst) (hell.comp measurable_fst) (hF0.comp measurable_fst)
    (hF1.comp measurable_fst) (hD.comp measurable_fst)
    (measurable_prefixHistoryRun (exactVarianceScore prior) (measurable_exactVarianceScore prior)
      s h z δ L ell N hs hh hz hδ hL hell).fst

end SqrtDiffusion.Algorithm.Execution
