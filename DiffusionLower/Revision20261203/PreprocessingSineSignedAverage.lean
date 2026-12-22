import DiffusionLower.Revision20261203.PreprocessingSineFreshOneHistory
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging a signed test against real fresh cost with only finite
unconditional expected cost. In particular, finite cost need not hold
uniformly conditional on every training and offline seed. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem averaged_signed_test_charges_finite_expected_cost
    (ν : Measure H) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (f : H × X → ℝ) (hF : Measurable f) (hf : ∀ z, |f z|≤1)
    (cost : H × X → ℝ≥0∞) (hc : Measurable cost)
    {k : ℕ} (_hk : 0<k)
    (hFinite : (∫⁻ z, cost z ∂(ν.prod μ))≠∞)
    (hOne : ∀ H0 : H, let q := ∫⁻ x, cost (H0,x) ∂μ
      q≠∞ → (∫ x, f (H0,x) ∂μ)≤2*(6*(k:ℝ≥0∞)⁻¹*q).toReal) :
    (∫ z, f z ∂(ν.prod μ))≤
      2*(6*(k:ℝ≥0∞)⁻¹*(∫⁻ z, cost z ∂(ν.prod μ))).toReal := by
  let C : H → ℝ≥0∞ := fun h => ∫⁻ x, cost (h,x) ∂μ
  have hC : Measurable C := Measurable.lintegral_prod_right' hc
  have hE : (∫⁻ h, C h ∂ν)=∫⁻ z, cost z ∂(ν.prod μ) :=
    (lintegral_prod _ hc.aemeasurable).symm
  have hT : (∫⁻ h, C h ∂ν)≠∞ := hE.trans_ne hFinite
  have hCtx := ae_lt_top hC hT
  have hI : Integrable f (ν.prod μ) :=
    (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hf z)
  have hCI : Integrable (fun h => (C h).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hC.aemeasurable hT
  have hh : (∫ h, ∫ x, f (h,x) ∂μ ∂ν)≤∫ h, (12/(k:ℝ))*(C h).toReal ∂ν := by
    apply integral_mono_ae hI.integral_prod_left (hCI.const_mul _)
    filter_upwards [hCtx] with h h0
    have hv := hOne h h0.ne
    change _≤2*(6*(k:ℝ≥0∞)⁻¹*C h).toReal at hv
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hv
    convert hv using 1
    ring
  rw [integral_prod _ hI]
  refine hh.trans_eq ?_
  rw [integral_const_mul,integral_toReal hC.aemeasurable hCtx,hE]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  ring

end
end DiffusionLower.Revision20261203
