import SqrtDiffusion.Probability.RareMixture
import SqrtDiffusion.Probability.HellingerMap

/-! # Run laws of the sampler for KL accuracy (`top_down_proof.tex`, Section 3.6, `alg:kl-sampler`)

`docs/implementation/V3-kl.md`.

A randomized sampler that makes finitely many score evaluations is modelled by the joint law
`R : Measure (Ω × ℕ)` of its *output* and of its *number of score evaluations* (the query count `𝒬`).
That the count is a natural number presupposes that the run terminates (almost surely, under the run law, which is assumed to be a probability measure); termination is an assumption of the model, not proved here; the output
law is `output R`, the expected query count is `expectedCount R`, and the statement "at most `N`
score evaluations on almost every execution" is `CountLE R N` (an a.e. statement; for the auxiliary sampler `auxSampler_count_le` is a genuine every-seed bound).

Algorithm `alg:kl-sampler` flips an independent coin of success probability `θ_r` *before any score
evaluation*, and then runs either the auxiliary sampler or the adaptive sampler with a prescribed
cap.  Its run law is therefore the mixture `probabilityMixture Q S θ_r` of the two run laws
(`Q` adaptive, `S` auxiliary), and the lemmas below compute the output law, the expected count and
the deterministic count of a mixture.  Nothing here concerns which score is used or whether a
density is evaluated; these properties of the algorithm are part of its construction and are not
modelled by a run law.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The output law of a run law. -/
def output (R : Measure (Ω × ℕ)) : Measure Ω := R.map Prod.fst

/-- The expected number of score evaluations of a run law (an extended real, without integrability). -/
def expectedCount (R : Measure (Ω × ℕ)) : ℝ≥0∞ := ∫⁻ ω, (ω.2 : ℝ≥0∞) ∂R

/-- At most `N` score evaluations on every execution (almost every execution of the run law). -/
def CountLE (R : Measure (Ω × ℕ)) (N : ℝ) : Prop := ∀ᵐ ω ∂R, (ω.2 : ℝ) ≤ N

instance isProbabilityMeasure_output (R : Measure (Ω × ℕ)) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (output R) :=
  by unfold output; infer_instance

theorem CountLE.mono {R : Measure (Ω × ℕ)} {N N' : ℝ} (h : CountLE R N) (hN : N ≤ N') :
    CountLE R N' :=
  Filter.Eventually.mono h fun _ hω => hω.trans hN

theorem expectedCount_le_of_countLE {R : Measure (Ω × ℕ)} [IsProbabilityMeasure R] {N : ℝ}
    (h : CountLE R N) : expectedCount R ≤ ENNReal.ofReal N := by
  unfold expectedCount
  calc ∫⁻ ω, (ω.2 : ℝ≥0∞) ∂R ≤ ∫⁻ _, ENNReal.ofReal N ∂R := by
        apply lintegral_mono_ae
        filter_upwards [h] with ω hω
        have : ((ω.2 : ℝ≥0∞)) = ENNReal.ofReal (ω.2 : ℝ) := by simp
        rw [this]
        exact ENNReal.ofReal_le_ofReal hω
    _ = ENNReal.ofReal N := by simp

/-- The output law of the coin-first mixture is the mixture of the output laws. -/
theorem output_probabilityMixture (Q S : Measure (Ω × ℕ)) (θ : ℝ) :
    output (probabilityMixture Q S θ) = probabilityMixture (output Q) (output S) θ := by
  unfold output probabilityMixture
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
  <;> exact measurable_fst.aemeasurable

theorem expectedCount_probabilityMixture (Q S : Measure (Ω × ℕ)) (θ : ℝ) :
    expectedCount (probabilityMixture Q S θ) =
      ENNReal.ofReal (1 - θ) * expectedCount Q + ENNReal.ofReal θ * expectedCount S := by
  unfold expectedCount probabilityMixture
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

theorem countLE_probabilityMixture {Q S : Measure (Ω × ℕ)} {θ : ℝ} {N N' : ℝ}
    (hQ : CountLE Q N) (hS : CountLE S N') : CountLE (probabilityMixture Q S θ) (max N N') := by
  unfold CountLE probabilityMixture
  rw [ae_add_measure_iff]
  constructor
  · exact (Measure.ae_smul_measure_le _) (Filter.Eventually.mono hQ fun _ h => h.trans (le_max_left _ _))
  · exact (Measure.ae_smul_measure_le _) (Filter.Eventually.mono hS fun _ h => h.trans (le_max_right _ _))

end SqrtDiffusion.Algorithm.V3KL
