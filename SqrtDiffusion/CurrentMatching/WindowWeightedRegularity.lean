import SqrtDiffusion.CurrentMatching.WindowPreprocessingInputs
import DiffusionLower.CurrentManuscript.RadialCutoff
import DiffusionLower.Revision20261203.PreprocessingWeightedRegularity

/-! The same all-positive-time paired spatial restriction is available
for the actual weighted radial-cutoff witnesses. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.SquareRoot.Revised
variable {d n : ℕ}

theorem weighted_radial_lipschitz (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {b esc t M : ℝ} (hb : 0<b) (hb1 : b<1) (he : 0<esc) (ht : 0<t)
    (hM : 0≤M) (hχ : ∀ z, |deriv Dense.cutoff z|≤M) (x y : Euc d) :
    ‖weightedPointwiseOracle b S esc t x-weightedPointwiseOracle b S esc t y‖≤
      (13+32*M)*((d:ℝ)/t+(d:ℝ)/t^2)*‖x-y‖ := by
  let ν := weightedCloudPrior b S
  let B := t⁻¹+4*(d:ℝ)/t^2
  let _ := weightedCloud_probability hd hn S hb.le hb1.le
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0<d by omega)
  have href : ‖referenceField d t x-referenceField d t y‖≤B*‖x-y‖ := by
    rw [referenceField_eq hd ht,referenceField_eq hd ht]
    have H := norm_sub_exactPhysicalScore_le (DiffusionLower.Cloud.Revised.reference d)
      (sqrt_nonneg _) ht (DiffusionLower.Cloud.Revised.ae_norm_reference_le d) x y
    simpa only [sq_sqrt (Nat.cast_nonneg d)] using H
  have htrue := weightedCloud_true_spatialLipschitz hd hn S hb.le hb1.le ht x y
  have hΔ : ‖weightedCloudCorrection b S t x-weightedCloudCorrection b S t y‖≤2*B*‖x-y‖ := by
    have heq : weightedCloudCorrection b S t x-weightedCloudCorrection b S t y=
        (exactScore ν t x-exactScore ν t y)-(referenceField d t x-referenceField d t y) := by
      rw [weightedCloud_score_identity hd hn S hb hb1 ht x,
        weightedCloud_score_identity hd hn S hb hb1 ht y]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add htrue href).trans_eq (by ring))
  have hrad := radial_cutoff_lipschitz (2*t/esc^2) (by positivity) hM hχ
    (weightedCloudCorrection b S t x) (weightedCloudCorrection b S t y)
  have hbound : B+(1+4*M)*(2*B)≤(13+32*M)*((d:ℝ)/t+(d:ℝ)/t^2) := by
    have hdR : (1:ℝ)≤d := by exact_mod_cast hd
    have h1 : (3+8*M)/t≤(13+32*M)*d/t :=
      div_le_div_of_nonneg_right (by nlinarith) ht.le
    have h2 : (12+32*M)*d/t^2≤(13+32*M)*d/t^2 := by gcongr; linarith
    dsimp only [B]
    convert add_le_add h1 h2 using 1 <;> ring
  simp only [weightedPointwiseOracle,ite_eq_left ht]
  have harg (z : Euc d) : 2*t*‖weightedCloudCorrection b S t z‖^2/esc^2=
      (2*t/esc^2)*‖weightedCloudCorrection b S t z‖^2 := by ring
  simp_rw [harg]
  calc
    _≤‖referenceField d t x-referenceField d t y‖+
      ‖Dense.cutoff ((2*t/esc^2)*‖weightedCloudCorrection b S t x‖^2) • weightedCloudCorrection b S t x-
        Dense.cutoff ((2*t/esc^2)*‖weightedCloudCorrection b S t y‖^2) • weightedCloudCorrection b S t y‖ := by
      rw [add_sub_add_comm]
      exact norm_add_le _ _
    _≤B*‖x-y‖+(1+4*M)*(2*B*‖x-y‖) :=
      add_le_add href (hrad.trans (mul_le_mul_of_nonneg_left hΔ (by positivity)))
    _=(B+(1+4*M)*(2*B))*‖x-y‖ := by ring
    _≤_ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem weightedUnitInput_both (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {esc b M : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1) (hM : 0≤M)
    (hχ : ∀ z, |deriv Dense.cutoff z|≤M) :
    weightedUnitInput hd hn S he hb hb1∈allTimePointwiseBothScoresClass d d 1 esc (13+32*M) := by
  have hp := weightedUnitInput_pointwise hd hn S he hb hb1
  refine ⟨hp,allTimePointwise_implies_scoreError _ he.le hp,?_⟩
  intro t ht x y
  let _ := weightedCloud_probability hd hn S hb.le hb1.le
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have htrue := weightedCloud_true_spatialLipschitz hd hn S hb.le hb1.le ht x y
  have hfirst : t⁻¹+4*(d:ℝ)/t^2≤(13+32*M)*((d:ℝ)/t+(d:ℝ)/t^2) := by
    have h1 : 1/t≤(13+32*M)*d/t := div_le_div_of_nonneg_right (by nlinarith) ht.le
    have h2 : 4*(d:ℝ)/t^2≤(13+32*M)*d/t^2 := by gcongr; linarith
    convert add_le_add h1 h2 using 1 <;> ring
  exact ⟨htrue.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hfirst) (norm_nonneg _)),
    by
      change ‖weightedPointwiseOracle b S esc t x-weightedPointwiseOracle b S esc t y‖≤_
      simpa only [mul_one] using weighted_radial_lipschitz hd hn S hb hb1 he ht hM hχ x y⟩

theorem weightedPhysicalInput_both (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {esc b M δ : ℝ} (he : 0<esc) (hb : 0<b) (hb1 : b<1) (hM : 0≤M)
    (hχ : ∀ z, |deriv Dense.cutoff z|≤M) (hδ : 0<δ) (hδ1 : δ≤1) :
    unitDilationInput hd hδ hδ1 (weightedUnitInput hd hn S he hb hb1)∈
      allTimePointwiseBothScoresClass d d δ esc (13+32*M) :=
  unitDilationInput_allTimePointwiseBoth hd hδ hδ1 _ (weightedUnitInput_both hd hn S he hb hb1 hM hχ)

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
