import SqrtDiffusion.Simulation.CappedRejectionTV
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The actual clipped-estimator acceptance coin

The raw proposal and signed estimator share their original seed. An independent
uniform coin implements acceptance with probability `min 2 (max 0 U) / 2`.
The accepted submeasure is derived by product integration, not assumed.
The Gaussian/Dirichlet/bridge construction of that raw seed remains separate.
-/

open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Simulation

/-- The source's clipped acceptance probability, defined on every real input. -/
noncomputable def clippedAcceptance (u : ℝ) : ℝ := min 2 (max 0 u) / 2

theorem clippedAcceptance_nonneg (u : ℝ) : 0 ≤ clippedAcceptance u := by
  unfold clippedAcceptance
  exact div_nonneg (le_min (by norm_num) (le_max_left _ _)) (by norm_num)

theorem clippedAcceptance_le_one (u : ℝ) : clippedAcceptance u ≤ 1 := by
  unfold clippedAcceptance
  have := min_le_left (2 : ℝ) (max 0 u)
  linarith

theorem continuous_clippedAcceptance : Continuous clippedAcceptance := by
  exact (continuous_const.min (continuous_const.max continuous_id)).div_const 2

/-- Lebesgue measure restricted to the unit interval has total mass exactly one. -/
noncomputable def uniformCoin : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniformCoin := by
  constructor
  simp [uniformCoin, Real.volume_Icc]

theorem uniformCoin_Iic (a : ℝ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    uniformCoin (Iic a) = ENNReal.ofReal a := by
  rw [uniformCoin, Measure.restrict_apply measurableSet_Iic]
  have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hta, ht0, _⟩
      exact ⟨ht0, hta⟩
    · rintro ⟨ht0, hta⟩
      exact ⟨hta, ht0, hta.trans ha1⟩
  rw [hset, Real.volume_Icc, sub_zero]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The independent uniform coin comparison, including both interval endpoints. -/
noncomputable def clippedAccept (U : Ω → ℝ) (w : Ω × ℝ) : Bool :=
  if w.2 ≤ clippedAcceptance (U w.1) then true else false

theorem measurable_clippedAccept (U : Ω → ℝ) (hU : Measurable U) :
    Measurable (clippedAccept U) := by
  exact Measurable.ite
    (measurableSet_le measurable_snd
      (continuous_clippedAcceptance.measurable.comp (hU.comp measurable_fst)))
    measurable_const measurable_const

/-- One source attempt retains the raw seed and appends only an independent acceptance coin. -/
noncomputable def clippedAttemptLaw (μ : Measure Ω) : Measure (Ω × ℝ) := μ.prod uniformCoin

instance (μ : Measure Ω) [IsProbabilityMeasure μ] : IsProbabilityMeasure (clippedAttemptLaw μ) := by
  unfold clippedAttemptLaw
  infer_instance

/-- The actual accepted output law is the raw seed weighted by its computed clipped statistic. -/
theorem clippedSingleAccepted_eq (μ : Measure Ω) (U : Ω → ℝ) (proposal : Ω → E)
    (hU : Measurable U) (hproposal : Measurable proposal) :
    singleAccepted (clippedAttemptLaw μ) (clippedAccept U) (proposal ∘ Prod.fst) =
      (μ.withDensity (fun ω => ENNReal.ofReal (clippedAcceptance (U ω)))).map proposal := by
  ext s hs
  have hp : Measurable (proposal ∘ (Prod.fst : Ω × ℝ → Ω)) := hproposal.comp measurable_fst
  have ha := measurableSet_acceptanceEvent (clippedAccept U) (measurable_clippedAccept U hU)
  rw [singleAccepted, Measure.map_apply hp hs, Measure.restrict_apply (hp hs),
    clippedAttemptLaw, Measure.prod_apply ((hp hs).inter ha),
    Measure.map_apply hproposal hs, withDensity_apply _ (hproposal hs),
    ← lintegral_indicator (hproposal hs)]
  apply lintegral_congr
  intro ω
  by_cases h : proposal ω ∈ s
  · have hsec : Prod.mk ω ⁻¹' ((proposal ∘ Prod.fst) ⁻¹' s ∩ acceptanceEvent (clippedAccept U)) =
        Iic (clippedAcceptance (U ω)) := by
      ext t
      simp [acceptanceEvent, clippedAccept, h]
    rw [hsec, uniformCoin_Iic _ (clippedAcceptance_nonneg _) (clippedAcceptance_le_one _)]
    simp [h]
  · have hsec : Prod.mk ω ⁻¹' ((proposal ∘ Prod.fst) ⁻¹' s ∩ acceptanceEvent (clippedAccept U)) =
        ∅ := by
      ext t
      simp [h]
    rw [hsec, measure_empty]
    simp [h]

/-- The unconditional acceptance mass is computed from the original raw seed law. -/
noncomputable def clippedAcceptedMass (μ : Measure Ω) (U : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (clippedAcceptance (U ω)) ∂μ

theorem clippedAcceptance_mass (μ : Measure Ω) (U : Ω → ℝ) (hU : Measurable U) :
    clippedAttemptLaw μ (acceptanceEvent (clippedAccept U)) = clippedAcceptedMass μ U := by
  have h := congrArg (fun ν : Measure Ω => ν Set.univ)
    (clippedSingleAccepted_eq μ U id hU measurable_id)
  rw [singleAccepted_univ (clippedAttemptLaw μ) (clippedAccept U) (id ∘ Prod.fst)
    measurable_fst] at h
  simpa [clippedAcceptedMass, Measure.map_id, withDensity_apply] using h

/-- The source's finite acceptance loop, for its as-yet separately constructed raw estimator seed. -/
noncomputable def clippedRejectionOutput (U : Ω → ℝ) (proposal : Ω → E) (fallback : E)
    (R : ℕ) : AttemptArray (Ω × ℝ) R → E :=
  runOutput (clippedAccept U) (proposal ∘ Prod.fst) fallback R

theorem measurable_clippedRejectionOutput (U : Ω → ℝ) (proposal : Ω → E) (fallback : E)
    (hU : Measurable U) (hproposal : Measurable proposal) (R : ℕ) :
    Measurable (clippedRejectionOutput U proposal fallback R) :=
  measurable_runOutput (clippedAccept U) (proposal ∘ Prod.fst) fallback
    (measurable_clippedAccept U hU) (hproposal.comp measurable_fst) R

noncomputable def clippedRejectionLaw (μ : Measure Ω) (U : Ω → ℝ) (proposal : Ω → E)
    (fallback : E) (R : ℕ) : Measure E :=
  outputLaw (clippedAttemptLaw μ) (clippedAccept U) (proposal ∘ Prod.fst) fallback R

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (proposal : Ω → E)
    (fallback : E) (R : ℕ) : IsProbabilityMeasure (clippedRejectionLaw μ U proposal fallback R) := by
  unfold clippedRejectionLaw
  infer_instance

theorem clippedRejectionLaw_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (proposal : Ω → E) (fallback : E)
    (hU : Measurable U) (hproposal : Measurable proposal) (R : ℕ) :
    clippedRejectionLaw μ U proposal fallback R =
      rejectionSum (1 - clippedAcceptedMass μ U) R •
        (μ.withDensity (fun ω => ENNReal.ofReal (clippedAcceptance (U ω)))).map proposal +
      (1 - clippedAcceptedMass μ U) ^ R • Measure.dirac fallback := by
  rw [clippedRejectionLaw,
    outputLaw_eq (clippedAttemptLaw μ) (clippedAccept U) (proposal ∘ Prod.fst) fallback
      (measurable_clippedAccept U hU) (hproposal.comp measurable_fst) R,
    clippedSingleAccepted_eq μ U proposal hU hproposal,
    rejection_eq_one_sub (clippedAttemptLaw μ) (clippedAccept U) (measurable_clippedAccept U hU),
    clippedAcceptance_mass μ U hU]

/-- The source's one-third B04 mass guarantee implies the exact finite-cap geometric loss. -/
theorem clippedExhaustion_le_two_thirds_pow (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hU : Measurable U) (hmass : (1 / 3 : ℝ≥0∞) ≤ clippedAcceptedMass μ U)
    (R : ℕ) :
    attemptArrayLaw (clippedAttemptLaw μ) R {a | runAccepted (clippedAccept U) R a = false} ≤
      (2 / 3 : ℝ≥0∞) ^ R := by
  apply exhaustion_le_two_thirds_pow (clippedAttemptLaw μ) (clippedAccept U)
    (measurable_clippedAccept U hU) _ R
  rwa [clippedAcceptance_mass μ U hU]

omit [MeasurableSpace Ω] in
/-- Every actual execution counts rejected attempts; the estimator's per-attempt count is explicit. -/
theorem clippedRejection_count (U : Ω → ℝ) (m R : ℕ) (a : AttemptArray (Ω × ℝ) R) :
    evaluationCount (clippedAccept U) (fun _ => perAttemptEvaluations m) R a ≤
      R * (m * (m + 1) / 2) :=
  boundedDriftRejection_count (clippedAccept U) m R a

end SqrtDiffusion.Simulation
