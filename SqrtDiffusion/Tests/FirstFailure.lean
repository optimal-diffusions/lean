import SqrtDiffusion.Tests.TolerantDecision
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Finite first-failure accounting

Failures need not be independent. Each first-failure event retains every
preceding success. The fresh-draw lemmas integrate a kernel on an
unnormalized set of histories known before the draw; they never condition on
later acceptance. Actual sampler histories and statistical estimates must
still instantiate this infrastructure.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Tests

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- All earlier rounds have succeeded; the current round is unrestricted. -/
def priorSuccess (bad : Fin N → Set Ω) (i : Fin N) : Set Ω :=
  {ω | ∀ j : Fin N, j < i → ω ∉ bad j}

/-- A failure now, with every earlier round retained as a success. -/
def firstFailure (bad : Fin N → Set Ω) (i : Fin N) : Set Ω :=
  priorSuccess bad i ∩ bad i

theorem measurableSet_priorSuccess (bad : Fin N → Set Ω)
    (hb : ∀ i, MeasurableSet (bad i)) (i : Fin N) :
    MeasurableSet (priorSuccess bad i) := by
  have he : priorSuccess bad i = ⋂ j : Fin N, ⋂ (_ : j < i), (bad j)ᶜ := by
    ext ω
    simp [priorSuccess]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hb j).compl

theorem measurableSet_firstFailure (bad : Fin N → Set Ω)
    (hb : ∀ i, MeasurableSet (bad i)) (i : Fin N) :
    MeasurableSet (firstFailure bad i) :=
  (measurableSet_priorSuccess bad hb i).inter (hb i)

omit [MeasurableSpace Ω] in
theorem firstFailure_pairwiseDisjoint (bad : Fin N → Set Ω) :
    Pairwise fun i j ↦ Disjoint (firstFailure bad i) (firstFailure bad j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hj.1 i hij hi.2
  · exact hi.1 j hji hj.2

omit [MeasurableSpace Ω] in
/-- Every failure has a first occurrence, including the empty chronology. -/
theorem iUnion_firstFailure (bad : Fin N → Set Ω) :
    (⋃ i, firstFailure bad i) = ⋃ i, bad i := by
  classical
  ext ω
  constructor
  · intro h
    rcases mem_iUnion.mp h with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi.2⟩
  · intro h
    rcases mem_iUnion.mp h with ⟨i, hi⟩
    have hex : ∃ k : ℕ, ∃ hk : k < N, ω ∈ bad ⟨k, hk⟩ := ⟨i, i.isLt, hi⟩
    obtain ⟨hk, hbad⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, hk⟩, ?_⟩
    refine ⟨?_, hbad⟩
    intro j hj hbj
    have hmin := Nat.find_min hex hj
    exact hmin ⟨j.isLt, hbj⟩

/-- Exact partition of the exceptional event by its finite first-failure rounds. -/
theorem measure_iUnion_bad_eq_sum_firstFailure (μ : Measure Ω)
    (bad : Fin N → Set Ω) (hb : ∀ i, MeasurableSet (bad i)) :
    μ (⋃ i, bad i) = ∑ i, μ (firstFailure bad i) := by
  rw [← iUnion_firstFailure bad, measure_iUnion (firstFailure_pairwiseDisjoint bad)
    (measurableSet_firstFailure bad hb), tsum_fintype]

/-- Conditional reduction: per-round estimates must still prove the premises. -/
theorem measure_iUnion_bad_le_sum_budget (μ : Measure Ω)
    (bad : Fin N → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (budget : Fin N → ℝ≥0∞) (hbudget : ∀ i, μ (firstFailure bad i) ≤ budget i) :
    μ (⋃ i, bad i) ≤ ∑ i, budget i := by
  rw [measure_iUnion_bad_eq_sum_firstFailure μ bad hb]
  exact Finset.sum_le_sum fun i _ ↦ hbudget i

section Kernel

variable {H G : Type*} [MeasurableSpace H] [MeasurableSpace G]

/-- An exception after a fresh draw, restricted to histories retained before it. -/
def retainedFailure (retained : Set H) (bad : Set (H × G)) : Set (H × G) :=
  (retained ×ˢ Set.univ) ∩ bad

theorem measurableSet_retainedFailure {retained : Set H} {bad : Set (H × G)}
    (hr : MeasurableSet retained) (hb : MeasurableSet bad) :
    MeasurableSet (retainedFailure retained bad) :=
  (hr.prod MeasurableSet.univ).inter hb

/-- The genuine pre-draw kernel formula retains the reaching/success indicator. -/
theorem measure_retainedFailure_eq (μ : Measure H) [SFinite μ]
    (κ : Kernel H G) [IsSFiniteKernel κ] (retained : Set H) (bad : Set (H × G))
    (hr : MeasurableSet retained) (hb : MeasurableSet bad) :
    (μ ⊗ₘ κ) (retainedFailure retained bad) =
      ∫⁻ h in retained, κ h {g | (h, g) ∈ bad} ∂μ := by
  rw [Measure.compProd_apply (measurableSet_retainedFailure hr hb),
    ← lintegral_indicator hr]
  apply lintegral_congr
  intro h
  by_cases hh : h ∈ retained
  · simp [retainedFailure, hh]
    rfl
  · simp [retainedFailure, hh]

/-- Weighted kernel estimates on prior histories suffice; no independence is required. -/
theorem measure_retainedFailure_le (μ : Measure H) [SFinite μ]
    (κ : Kernel H G) [IsSFiniteKernel κ] (retained : Set H) (bad : Set (H × G))
    (hr : MeasurableSet retained) (hb : MeasurableSet bad) (δ : H → ℝ≥0∞)
    (hδ : ∀ h ∈ retained, κ h {g | (h, g) ∈ bad} ≤ δ h) :
    (μ ⊗ₘ κ) (retainedFailure retained bad) ≤ ∫⁻ h in retained, δ h ∂μ := by
  rw [measure_retainedFailure_eq μ κ retained bad hr hb]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem hr hδ)

/-- Constant per-draw bound times the unnormalized probability of reaching the round. -/
theorem measure_retainedFailure_le_const (μ : Measure H) [SFinite μ]
    (κ : Kernel H G) [IsSFiniteKernel κ] (retained : Set H) (bad : Set (H × G))
    (hr : MeasurableSet retained) (hb : MeasurableSet bad) (δ : ℝ≥0∞)
    (hδ : ∀ h ∈ retained, κ h {g | (h, g) ∈ bad} ≤ δ) :
    (μ ⊗ₘ κ) (retainedFailure retained bad) ≤ δ * μ retained := by
  simpa only [setLIntegral_const] using
    measure_retainedFailure_le μ κ retained bad hr hb (fun _ ↦ δ) hδ

end Kernel

end SqrtDiffusion.Tests
