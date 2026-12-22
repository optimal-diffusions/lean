import SqrtDiffusion.CurrentMatching.ExactProductJoin
import SqrtDiffusion.CurrentMatching.ExactSignedKernels

/-! The amplified finite experiment is the deterministic decoded image
of the literal physical repeated target, with independent Gaussian blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203
variable {M n : ℕ}

theorem joined_pi_law (P : Measure (Euc n)) [IsProbabilityMeasure P] (J : ℕ) :
    (Measure.pi (fun _ : Fin J => P)).map (join n J) = prior P J := by
  rw [← blocks_prior P J,Measure.map_map (measurable_join n J) (measurable_blocks n J)]
  have he : join n J ∘ blocks n J = id := funext (join_blocks n J)
  rw [he,Measure.map_id]

def decode (zPlus zMinus : Fin M → Euc n) (j₀ : Fin M × Bool) (J : ℕ)
    (x : Euc (dim n J)) : Fin J → Fin M × Bool :=
  fun i => nearestDecoder (signedLabeledCenter zPlus zMinus) j₀ (blocks n J x i)

theorem measurable_decode (zPlus zMinus : Fin M → Euc n) (j₀ : Fin M × Bool) (J : ℕ) :
    Measurable (decode zPlus zMinus j₀ J) :=
  Measurable.of_eval fun i => (nearestDecoder_measurable _ _).comp
    ((measurable_pi_apply i).comp (measurable_blocks n J))

theorem decoded_target_law (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc n)
    (j₀ : Fin M × Bool) (J : ℕ) {δ : ℝ} (hδ : 0<δ) :
    (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ).map
      (decode zPlus zMinus j₀ J) =
      Measure.pi (fun _ : Fin J => ExactSigned.decodedLaw B u zPlus zMinus j₀ δ) := by
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  let := isProbabilityMeasure_smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ
  let f := fun x : Fin J → Euc n => fun i => nearestDecoder (signedLabeledCenter zPlus zMinus) j₀ (x i)
  have hf : Measurable f := Measurable.of_eval fun i => (nearestDecoder_measurable _ _).comp (measurable_pi_apply i)
  change (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ).map (f ∘ blocks n J) = _
  rw [← Measure.map_map hf (measurable_blocks n J),blocks_smoothed _ J hδ,
    Measure.pi_map_pi (fun _ => (nearestDecoder_measurable _ _).aemeasurable)]
  simp only [ExactSigned.decodedLaw_actual hM hB u hu]

end SqrtDiffusion.CurrentMatching.ExactProduct
