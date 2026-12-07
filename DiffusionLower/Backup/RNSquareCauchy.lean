import DiffusionLower.Backup.ClippingMean

/-!
# Finite RN-square transfer and conditional scalar closure

C1 of the independently reviewed actual clipping contract, released by the
coordinator on 2026-10-17. Real change of measure follows integrability.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {Ω : Type*} [MeasurableSpace Ω]

/-- RN-square Cauchy--Schwarz gives actual integrability under the changed law. -/
theorem integral_le_sqrt_rnSquare_mul (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hpq : p ≪ q) (hR : rnSquare p q ≠ ∞)
    {f : Ω → ℝ} (hf : Measurable f) (_hf0 : ∀ x, 0 ≤ f x)
    (hf2 : Integrable (fun x => f x^2) q) :
    Integrable f p ∧ (∫ x, f x ∂p) ≤
      Real.sqrt ((rnSquare p q).toReal*(∫ x, f x^2 ∂q)) := by
  have hr : MemLp (fun x => (p.rnDeriv q x).toReal) 2 q :=
    (memLp_two_iff_integrable_sq (Measure.measurable_rnDeriv p q).ennreal_toReal.aestronglyMeasurable).mpr
      (integrable_rnReal_sq p q hR)
  have hfm : MemLp f 2 q := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hprod := hr.integrable_mul hfm
  have hi : Integrable f p := (integrable_toReal_rnDeriv_mul_iff hpq).mp hprod
  have hcs := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq q
    (fun x => (p.rnDeriv q x).toReal) f hr hfm
  rw [integral_toReal_rnDeriv_mul hpq,integral_rnReal_sq] at hcs
  exact ⟨hi,Real.le_sqrt_of_sq_le hcs⟩

/-- The inverse bounded tilt transfers nonnegative integrals with the same exp(2B). -/
theorem integral_base_le_exp_mul_tilt (q : Measure Ω) [IsProbabilityMeasure q]
    {h : Ω → ℝ} (hh : Measurable h) {B : ℝ} (_hB : 0 ≤ B)
    (hb : ∀ x, |h x| ≤ B) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hi : Integrable f (q.tilted h)) :
    Integrable f q ∧ (∫ x, f x ∂q) ≤ Real.exp (2*B)*(∫ x, f x ∂q.tilted h) := by
  have hhq := integrable_exp_of_abs_bounded q hh hb
  let := isProbabilityMeasure_tilted hhq
  have hbneg : ∀ x, |(-h) x| ≤ B := by intro x; simpa using hb x
  have ht := ClippingMean.clipped_density_transfer (q.tilted h) (-h) f hh.neg hf hf0 hi B
    (fun x => (abs_le.mp (hbneg x)).2) (bounded_exp_normalizer (q.tilted h) hh.neg hbneg).1
  simpa only [tilted_neg_same hhq] using ht

/-- Solve the conditional quadratic inequality before integrating over the state. -/
theorem nonnegative_bootstrap {E F : ℝ} (_hE : 0 ≤ E) (hF : 0 ≤ F)
    (hs : E^2 ≤ F*(1+E)) : E ≤ Real.sqrt F+F := by
  have hr := Real.sq_sqrt hF
  have hr0 := Real.sqrt_nonneg F
  by_contra hn
  have hgt : Real.sqrt F+F < E := lt_of_not_ge hn
  have hEp : 0 < E := by linarith
  have hgap : Real.sqrt F < E-F := by linarith
  have hm := mul_lt_mul_of_pos_left hgap hEp
  have hl := mul_le_mul_of_nonneg_right (show Real.sqrt F ≤ E by linarith) hr0
  nlinarith

theorem nonnegative_sqrt_bootstrap {E M a : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : E ≤ a*Real.sqrt ((1+E)*M)) :
    E ≤ Real.sqrt (a^2*M)+a^2*M := by
  apply nonnegative_bootstrap hE (by positivity)
  have hs := (sq_le_sq₀ hE (mul_nonneg ha (Real.sqrt_nonneg _))).mpr hb
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (1+E)*M)] at hs
  nlinarith

end DiffusionLower.Backup
