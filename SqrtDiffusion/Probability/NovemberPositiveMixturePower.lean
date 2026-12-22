module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Weighted Hölder and Tonelli for a positive integral mixture. This
gives the replica estimate without needing a general Bochner Minkowski
integral inequality, and includes zero replica mass without division. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Probability.November

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The weighted Hölder estimate, with a genuine density and no normalization. -/
theorem lintegral_weight_mul_rpow_le
    (μ : Measure X) {q : ℝ} (hq : 1 < q)
    {w f : X → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ x, w x * f x ∂μ) ^ q ≤
      (∫⁻ x, w x ∂μ) ^ (q-1) * ∫⁻ x, w x * f x ^ q ∂μ := by
  let ν := μ.withDensity w
  let r := Real.conjExponent q
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq
  have hν : ν Set.univ = ∫⁻ x, w x ∂μ := by
    change (μ.withDensity w) Set.univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hf₁ : (∫⁻ x, f x ∂ν) = ∫⁻ x, w x * f x ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hw hf
  have hfq : (∫⁻ x, f x ^ q ∂ν) = ∫⁻ x, w x * f x ^ q ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hw (hf.pow_const q)
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hqr
    (f := f) (g := fun _ => 1) hf.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at H
  have hp := ENNReal.rpow_le_rpow H hqr.nonneg
  have he : (1 / r) * q = q - 1 := by
    have hs := hqr.one_div_add_one_div
    rw [one_div_one] at hs
    calc
      (1 / r) * q = (1 - 1 / q) * q := by rw [show 1 / r = 1 - 1 / q by linarith]
      _ = q - 1 := by rw [sub_mul, one_mul, one_div_mul_cancel hqr.ne_zero]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.nonneg, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne_zero, ENNReal.rpow_one,
    he, hf₁, hfq, hν, mul_comm] at hp
  exact hp

/-- If every normalized section has Gaussian (or arbitrary) q-power
integral at most one, the positive mixture pays exactly the q-power of
its total weight. Tonelli applies without any Bochner integrability premise. -/
theorem lintegral_rpow_positive_mixture_le
    (μ : Measure X) [SFinite μ] (γ : Measure Y) [SFinite γ] {q : ℝ} (hq : 1 < q)
    {w : X → ℝ≥0∞} {f : X × Y → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f)
    (hsec : ∀ x, (∫⁻ y, f (x,y) ^ q ∂γ) ≤ 1) :
    (∫⁻ y, (∫⁻ x, w x * f (x,y) ∂μ) ^ q ∂γ) ≤
      (∫⁻ x, w x ∂μ) ^ q := by
  let W := ∫⁻ x, w x ∂μ
  have hM : Measurable (fun p : X × Y => w p.1 * f p ^ q) :=
    (hw.comp measurable_fst).mul (hf.pow_const q)
  have hsecM : Measurable (fun y => ∫⁻ x, w x * f (x,y) ^ q ∂μ) :=
    (hM.comp measurable_swap).lintegral_prod_right'
  calc
    _ ≤ ∫⁻ y, W ^ (q-1) * (∫⁻ x, w x * f (x,y) ^ q ∂μ) ∂γ := by
      apply lintegral_mono
      intro y
      exact lintegral_weight_mul_rpow_le μ hq hw (hf.comp measurable_prodMk_right)
    _ = W ^ (q-1) * (∫⁻ x, w x * (∫⁻ y, f (x,y) ^ q ∂γ) ∂μ) := by
      rw [lintegral_const_mul _ hsecM, lintegral_lintegral_swap
        (show AEMeasurable (fun p : Y × X => w p.2 * f (p.2,p.1) ^ q) (γ.prod μ) from
          (hM.comp measurable_swap).aemeasurable)]
      congr 1
      apply lintegral_congr
      intro x
      exact lintegral_const_mul _ ((hf.comp measurable_prodMk_left).pow_const q)
    _ ≤ W ^ (q-1) * W := by
      refine mul_le_mul_of_nonneg_left (lintegral_mono fun x => ?_) zero_le
      exact (mul_le_mul_of_nonneg_left (hsec x) zero_le).trans_eq (mul_one _)
    _ = _ := by
      change W ^ (q-1) * W = W ^ q
      calc
        _ = W ^ (q-1) * W ^ (1:ℝ) := by rw [ENNReal.rpow_one]
        _ = W ^ ((q-1)+1) := (ENNReal.rpow_add_of_nonneg _ _
          (sub_nonneg.mpr hq.le) (by norm_num)).symm
        _ = _ := by rw [sub_add_cancel]

end SqrtDiffusion.Probability.November
