import DiffusionLower.Revision20261203.PreprocessingExactReconstructionTV
import SqrtDiffusion.CurrentMatching.ExactFiniteLawDecoder

/-! The actual Gaussian-smoothed signed-pair family retains a fixed
finite-alphabet TV gap after nearest-center decoding. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactSigned
open DiffusionLower DiffusionLower.Revision20261203
variable {M d : ℕ}

def decodedLaw (B : ℝ) (u : Euc M) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) : Measure (Fin M × Bool) :=
  (smoothed ((signedTrainingLaw B u).map (signedLabeledCenter zPlus zMinus)) δ).map
    (nearestDecoder (signedLabeledCenter zPlus zMinus) j₀)

theorem decodedLaw_probability (hM : 0 < M) (B : ℝ) (u : Euc M)
    (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) (δ : ℝ) :
    IsProbabilityMeasure (decodedLaw B u zPlus zMinus j₀ δ) := by
  let _ := signedTrainingLaw_probability hM B u
  let _ : IsProbabilityMeasure ((signedTrainingLaw B u).map (signedLabeledCenter zPlus zMinus)) :=
    (Measure.isProbabilityMeasure_map_iff (signedLabeledCenter_measurable zPlus zMinus).aemeasurable).2 inferInstance
  let _ := isProbabilityMeasure_smoothed ((signedTrainingLaw B u).map (signedLabeledCenter zPlus zMinus)) δ
  exact (Measure.isProbabilityMeasure_map_iff (nearestDecoder_measurable _ j₀).aemeasurable).2 inferInstance

theorem decodedLaw_actual (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) :
    decodedLaw B u zPlus zMinus j₀ δ =
      (smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ).map
        (nearestDecoder (signedLabeledCenter zPlus zMinus) j₀) := by
  rw [decodedLaw,signedTrainingLaw_physical hM hB u hu]

theorem training_estimate (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (i : Fin M) :
    signedPairEstimate B (signedTrainingLaw B u) i = u i := by
  have hMR : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [signedPairEstimate,signedTrainingLaw_singleton hM hB u hu,
    signedTrainingLaw_singleton hM hB u hu]
  unfold signWeight
  simp only [ite_true,one_mul,Bool.false_eq_true,ite_false]
  field_simp
  ring

theorem training_gap (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u v : Euc M) (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ B) :
    let _ := signedTrainingLaw_probability hM B u
    let _ := signedTrainingLaw_probability hM B v
    (∑ i, |u i-v i|)/(2*B*M) ≤ totalVariationDistance (signedTrainingLaw B u) (signedTrainingLaw B v) := by
  intro _ _
  have h := signedPair_reconstruction_error hM hB u.ofLp
    (signedTrainingLaw B u) (signedTrainingLaw B v) (signedTrainingLaw_singleton hM hB u hu)
  simpa only [training_estimate hM hB v hv] using h

theorem decoded_gap (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u v : Euc M) (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ B)
    (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i-
      signedLabeledCenter zPlus zMinus j‖^2)
    (hFar : (M:ℝ)/64 ≤ ∑ i, |u i-v i|)
    (hNoise : (4*M:ℝ)*Real.exp (-(d:ℝ)/8) ≤ 1/(256*B)) :
    let _ := decodedLaw_probability hM B u zPlus zMinus j₀ δ
    let _ := decodedLaw_probability hM B v zPlus zMinus j₀ δ
    1/(256*B) ≤ totalVariationDistance (decodedLaw B u zPlus zMinus j₀ δ)
      (decodedLaw B v zPlus zMinus j₀ δ) := by
  intro _ _
  let Pu := signedTrainingLaw B u
  let Pv := signedTrainingLaw B v
  let _ := signedTrainingLaw_probability hM B u
  let _ := signedTrainingLaw_probability hM B v
  have huErr := nearestDecoder_terminal_totalVariation Pu (signedLabeledCenter zPlus zMinus) j₀ hδ hSep
  have hvErr := nearestDecoder_terminal_totalVariation Pv (signedLabeledCenter zPlus zMinus) j₀ hδ hSep
  change totalVariationDistance Pu (decodedLaw B u zPlus zMinus j₀ δ) ≤ _ at huErr
  change totalVariationDistance Pv (decodedLaw B v zPlus zMinus j₀ δ) ≤ _ at hvErr
  have ht := (totalVariationDistance_triangle Pu (decodedLaw B u zPlus zMinus j₀ δ) Pv).trans
    (add_le_add le_rfl (totalVariationDistance_triangle (decodedLaw B u zPlus zMinus j₀ δ)
      (decodedLaw B v zPlus zMinus j₀ δ) Pv))
  rw [totalVariationDistance_comm (decodedLaw B v zPlus zMinus j₀ δ) Pv] at ht
  have hgap := training_gap hM hB u v hu hv
  have hMR : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hscale : (M:ℝ)/64/(2*B*M) = 1/(128*B) := by field_simp; ring
  have hfar := (div_le_div_of_nonneg_right hFar (by positivity : 0 ≤ (2*B*M:ℝ))).trans hgap
  rw [hscale] at hfar
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at huErr hvErr
  change 1/(128*B) ≤ totalVariationDistance Pu Pv at hfar
  have htwo : (1:ℝ)/(128*B) = 2*(1/(256*B)) := by ring
  rw [htwo] at hfar
  nlinarith

end SqrtDiffusion.CurrentMatching.ExactSigned
