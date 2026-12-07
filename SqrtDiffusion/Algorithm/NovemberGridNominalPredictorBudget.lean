import SqrtDiffusion.Predictor.NovemberCausalScoreGate
import SqrtDiffusion.Algorithm.NovemberGridBadCount
import SqrtDiffusion.Algorithm.NovemberGridSelectorLearnedQuery

/-! Feed exact learned MSEs into a retained predictor failure budget. This
reduces the missing predictor-specific proof to its two actual obligations:
localized query domination on the strict preceding successes, and the
deterministic implication from all successful queries to the returned row. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- First bad query on an *unnormalized* starting/seed measure. The score
threshold is applied on the current Gaussian retention event, so each
localization failure is paid only once. -/
theorem measure_bad_output_le_first_retained_query_cost
    (M : Measure X) (m : ℕ) (bad : Set X)
    (keep : ℕ → Set X) (query : ℕ → X → Y) (err : ℕ → Y → ℝ≥0∞)
    (r : ℕ → ℝ≥0∞) (Q : ℕ → Measure Y) (d L : ℕ → ℝ≥0∞)
    (hQuery : ∀ i : Fin m, Measurable (query i))
    (hErr : ∀ i : Fin m, Measurable (err i))
    (hr₀ : ∀ i : Fin m, r i ≠ 0) (hrTop : ∀ i : Fin m, r i ≠ ∞) :
    let failure := fun i => (keep i)ᶜ ∪ {x | r i ≤ err i (query i x)}
    let pre := fun i => precedingSuccess univ failure i
    bad ⊆ (⋃ i : Fin m, failure i) →
    (∀ i : Fin m, (M.restrict (pre i ∩ keep i)).map (query i) ≤ L i • Q i) →
    (∀ i : Fin m, M (pre i ∩ (keep i)ᶜ) ≤ d i) →
    M bad ≤ ∑ i : Fin m, (d i+L i*((∫⁻ z, err i z ∂Q i)/r i)) := by
  dsimp only
  intro hCover hDom hDrop
  let F := fun i => (keep i)ᶜ ∪ {x | r i ≤ err i (query i x)}
  let pre := fun i => precedingSuccess univ F i
  have hSubset : bad ⊆ univ ∩ ⋃ i : Fin m, F i := fun x hx => ⟨mem_univ _,hCover hx⟩
  refine (measure_mono hSubset).trans (measure_failure_le_of_first M univ F m _ ?_)
  intro i
  let U : Set Y := {z | r i ≤ err i z}
  have hU : MeasurableSet U := measurableSet_le measurable_const (hErr i)
  have hS : firstFailureAt univ F i.val ⊆
      (pre i ∩ (keep i)ᶜ) ∪ ((query i) ⁻¹' U ∩ (pre i ∩ keep i)) := by
    intro x hx
    by_cases hk : x ∈ keep i
    · have hu : x ∈ (query i) ⁻¹' U := hx.2.resolve_left (fun h => h hk)
      exact Or.inr ⟨hu,hx.1,hk⟩
    · exact Or.inl ⟨hx.1,hk⟩
  have hq : Q i U ≤ (∫⁻ z, err i z ∂Q i)/r i :=
    meas_ge_le_lintegral_div (μ := Q i) (hErr i).aemeasurable (hr₀ i) (hrTop i)
  have hKeep : M ((query i) ⁻¹' U ∩ (pre i ∩ keep i)) ≤ L i*((∫⁻ z, err i z ∂Q i)/r i) := by
    have hh := Measure.le_iff'.1 (hDom i) U
    rw [Measure.map_apply (hQuery i) hU, Measure.restrict_apply (hU.preimage (hQuery i)),
      Measure.smul_apply] at hh
    exact hh.trans (mul_le_mul' le_rfl hq)
  exact (measure_mono hS).trans ((measure_union_le _ _).trans (add_le_add (hDrop i) hKeep))

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Specialization to the exact nominal retained product required by
`analyticPanel_exactLaw_badCount_le_actual_source_picard_predictor`.
This includes the cache query by placing it at index zero. `clock i`
is the actual deterministic shifted time of query i. The only supplied
failure information is the source program's causal first-failure
domination and observable success implication. -/
theorem nominal_predictorBad_le_actual_MSE
    {N J : ℕ} {V A : Type} [MeasurableSpace V] [MeasurableSpace A]
    (prior : Measure E) [IsProbabilityMeasure prior] (ν : Measure V) [IsProbabilityMeasure ν]
    (s : Site N) (j : Level J) (time : ℝ) (retained : Set E)
    (predict : (State N E × Level J) × V → A)
    (PredGood : Site N → Level J → Set (E × A)) (m : ℕ)
    (oracle : ℝ × E → E) (hOracle : Measurable oracle) (clock : ℕ → ℝ)
    (keep : ℕ → Set (E × V)) (query : ℕ → E × V → E)
    (hQuery : ∀ i : Fin m, Measurable (query i))
    (r d L : ℕ → ℝ≥0∞)
    (hr₀ : ∀ i : Fin m, r i ≠ 0) (hrTop : ∀ i : Fin m, r i ≠ ∞) :
    let M := ((Channel.outputLaw prior time).restrict retained).prod ν
    let F := fun i => (keep i)ᶜ ∪
      {v | r i ≤ learnedErrorSq prior oracle (clock i) (query i v)}
    let pre := fun i => precedingSuccess univ F i
    predictorBad predict PredGood s j ⊆ (⋃ i : Fin m, F i) →
    (∀ i : Fin m, (M.restrict (pre i ∩ keep i)).map (query i) ≤
      L i • Channel.outputLaw prior (clock i)) →
    (∀ i : Fin m, M (pre i ∩ (keep i)ᶜ) ≤ d i) →
    M (predictorBad predict PredGood s j) ≤
      ∑ i : Fin m, (d i+L i*((∫⁻ z, learnedErrorSq prior oracle (clock i) z
        ∂Channel.outputLaw prior (clock i))/r i)) := by
  exact measure_bad_output_le_first_retained_query_cost _ m _ keep query
    (fun i => learnedErrorSq prior oracle (clock i)) r (fun i => Channel.outputLaw prior (clock i)) d L
    hQuery (fun i => measurable_learnedErrorSq prior oracle hOracle (clock i)) hr₀ hrTop

end SqrtDiffusion.NovemberGridPadding.SinglePath
