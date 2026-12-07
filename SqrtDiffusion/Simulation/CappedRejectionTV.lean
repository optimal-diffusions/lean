import SqrtDiffusion.Simulation.CappedRejection

/-!
# The exact fallback contribution to total variation

Normalization is used only after proving that the single-attempt accepted
mass is positive. The finite output is the normalized accepted law mixed
with the explicit exhaustion fallback. T1's event-supremum TV convention
therefore charges at most the exhaustion probability.
-/

open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Simulation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Normalize the actual single-attempt accepted submeasure. Positivity is a separate guard. -/
noncomputable def normalizedAccepted (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E) :
    Measure E := (μ (acceptanceEvent accept))⁻¹ • singleAccepted μ accept proposal

theorem normalizedAccepted_isProbabilityMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (hproposal : Measurable proposal)
    (hmass : μ (acceptanceEvent accept) ≠ 0) :
    IsProbabilityMeasure (normalizedAccepted μ accept proposal) := by
  constructor
  rw [normalizedAccepted, Measure.smul_apply, singleAccepted_univ μ accept proposal hproposal]
  exact ENNReal.inv_mul_cancel hmass (measure_ne_top μ _)

theorem singleAccepted_eq_mass_smul_normalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (hmass : μ (acceptanceEvent accept) ≠ 0) :
    singleAccepted μ accept proposal =
      μ (acceptanceEvent accept) • normalizedAccepted μ accept proposal := by
  rw [normalizedAccepted, smul_smul, ENNReal.mul_inv_cancel hmass (measure_ne_top μ _), one_smul]

theorem rejectionSum_mul_mass_add_pow_eq_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    rejectionSum (μ (rejectionEvent accept)) R * μ (acceptanceEvent accept) +
      μ (rejectionEvent accept) ^ R = 1 := by
  have h := congrArg (fun ν : Measure E => ν Set.univ)
    (outputLaw_eq μ accept proposal fallback haccept hproposal R)
  simpa only [measure_univ, Measure.add_apply, Measure.smul_apply,
    singleAccepted_univ μ accept proposal hproposal, smul_eq_mul, mul_one] using h.symm

theorem outputLaw_eq_mixture (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal)
    (hmass : μ (acceptanceEvent accept) ≠ 0) (R : ℕ) :
    outputLaw μ accept proposal fallback R =
      (1 - μ (rejectionEvent accept) ^ R) • normalizedAccepted μ accept proposal +
        μ (rejectionEvent accept) ^ R • Measure.dirac fallback := by
  rw [outputLaw_eq μ accept proposal fallback haccept hproposal R,
    singleAccepted_eq_mass_smul_normalized μ accept proposal hmass, smul_smul]
  rw [ENNReal.eq_sub_of_add_eq (by finiteness : μ (rejectionEvent accept) ^ R ≠ ∞)
    (rejectionSum_mul_mass_add_pow_eq_one μ accept proposal fallback haccept hproposal R)]

/-- T1-normalized total variation counts exhaustion once, including the zero-cap case. -/
theorem totalVariation_output_accepted_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal)
    (hmass : μ (acceptanceEvent accept) ≠ 0) (R : ℕ) :
    letI := normalizedAccepted_isProbabilityMeasure μ accept proposal hproposal hmass
    totalVariationDistance (outputLaw μ accept proposal fallback R)
      (normalizedAccepted μ accept proposal) ≤
        (μ (rejectionEvent accept) ^ R).toReal := by
  let := normalizedAccepted_isProbabilityMeasure μ accept proposal hproposal hmass
  let q := μ (rejectionEvent accept) ^ R
  let ν : Measure E := normalizedAccepted μ accept proposal
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hq : q ≤ 1 := pow_le_one₀ zero_le prob_le_one
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hctop : 1 - q ≠ ∞ := by finiteness
  apply totalVariationDistance_le_of_forall
  intro s hs
  have hevent : (outputLaw μ accept proposal fallback R).real s =
      (1 - q.toReal) * ν.real s + q.toReal * (Measure.dirac fallback).real s := by
    rw [measureReal_def, outputLaw_eq_mixture μ accept proposal fallback haccept hproposal hmass R,
      Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    change ((1 - q) * ν s + q * Measure.dirac fallback s).toReal = _
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hctop (measure_ne_top ν s))
      (ENNReal.mul_ne_top hqtop (measure_ne_top (Measure.dirac fallback) s)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top,
      ENNReal.toReal_one]
    rfl
  change |(outputLaw μ accept proposal fallback R).real s - ν.real s| ≤ q.toReal
  rw [hevent]
  have hn0 : 0 ≤ ν.real s := measureReal_nonneg
  have hn1 : ν.real s ≤ 1 := measureReal_le_one
  have hd0 : 0 ≤ (Measure.dirac fallback).real s := measureReal_nonneg
  have hd1 : (Measure.dirac fallback).real s ≤ 1 := measureReal_le_one
  have hdiff : |(Measure.dirac fallback).real s - ν.real s| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |(1 - q.toReal) * ν.real s + q.toReal * (Measure.dirac fallback).real s - ν.real s| =
        q.toReal * |(Measure.dirac fallback).real s - ν.real s| := by
      rw [show (1 - q.toReal) * ν.real s + q.toReal * (Measure.dirac fallback).real s -
        ν.real s = q.toReal * ((Measure.dirac fallback).real s - ν.real s) by ring,
        abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ q.toReal * 1 := mul_le_mul_of_nonneg_left hdiff ENNReal.toReal_nonneg
    _ = q.toReal := mul_one _

end SqrtDiffusion.Simulation
