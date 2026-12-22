import DiffusionLower.Revision20261203.PreprocessingPosteriorBasic

/-! The real Gaussian conditional kernel preserves its input marginal
when averaged against the real terminal reference, and transporting a
likelihood ratio through it is literal conditional expectation. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

variable {m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "pos" => Dense.PhysicalChannel.smoothedDensity_pos

private theorem posterior_weight_lintegral_mul
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f a : X → ℝ≥0∞)
    (hf : Measurable f) (ha : Measurable a) {g : ℝ≥0∞}
    (hg0 : g ≠ 0) (hgT : g ≠ ∞) :
    g*(∫⁻ y, f y ∂μ.withDensity (fun y => a y/g)) = ∫⁻ y, a y*f y ∂μ := by
  have hAg : Measurable (fun y => a y/g) := ha.div_const g
  rw [lintegral_withDensity_eq_lintegral_mul _ hAg hf,← lintegral_const_mul _ (hAg.mul hf)]
  apply lintegral_congr
  intro y
  change g*((a y/g)*f y)=a y*f y
  calc
    _ = ((g⁻¹*g)*a y)*f y := by rw [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hg0 hgT,one_mul]

private theorem kernel_preserves_source_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (ν : Measure X) [SigmaFinite ν] [SigmaFinite μ]
    (u : X → Y → ℝ≥0∞) (hu : Measurable (fun p : X × Y => u p.1 p.2))
    (hU : ∀ y, (∫⁻ x, u x y ∂ν)=1)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, u x y*f y ∂μ ∂ν) = ∫⁻ y, f y ∂μ := by
  have hm : Measurable (fun p : X × Y => u p.1 p.2*f p.2) :=
    hu.fun_mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro y
  have h : Measurable (fun x => u x y) := hu.comp measurable_prodMk_right
  calc
    _ = ∫⁻ x, f y*u x y ∂ν := lintegral_congr (fun x => mul_comm _ _)
    _ = f y*(∫⁻ x, u x y ∂ν) := lintegral_const_mul _ h
    _ = _ := by rw [hU y,mul_one]

private theorem posterior_physical_posDensity (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Pst μ t x=μ.withDensity (fun y => ENNReal.ofReal (gaussianKernel m t (x-y)) /
      ENNReal.ofReal (smoothedDensity μ t x)) :=
  (Dense.PhysicalChannel.posterior_eq_withDensity μ ht x).trans
    (congrArg μ.withDensity (funext fun _ => ENNReal.ofReal_div_of_pos (pos μ ht x)))

theorem actual_gaussian_posterior_disintegration (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (f : Euc m → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x) * (∫⁻ y, f y ∂Pst μ t x) ∂volume) =
      ∫⁻ y, f y ∂μ := by
  let U := fun x y : Euc m => ENNReal.ofReal (gaussianKernel m t (x-y))
  have hU : Measurable (fun p : Euc m × Euc m => U p.1 p.2) := by
    unfold U gaussianKernel; fun_prop
  have hPoint (x : Euc m) :
      ENNReal.ofReal (smoothedDensity μ t x)*(∫⁻ y, f y ∂Pst μ t x) =
        ∫⁻ y, U x y*f y ∂μ := by
    have hg := pos μ ht x
    have hD := posterior_physical_posDensity μ ht x
    have hF : Measurable (U x) := by unfold U gaussianKernel; fun_prop
    exact (congrArg (fun W : Measure (Euc m) =>
      ENNReal.ofReal (smoothedDensity μ t x)*(∫⁻ y, f y ∂W)) hD).trans
        (posterior_weight_lintegral_mul μ f (U x) hf hF (ENNReal.ofReal_pos.mpr hg).ne'
          ENNReal.ofReal_ne_top)
  calc
    _ = ∫⁻ x, ∫⁻ y, U x y*f y ∂μ ∂volume := lintegral_congr hPoint
    _ = _ := kernel_preserves_source_lintegral μ volume U hU
      (fun y => lintegral_gaussian_kernel_eq_one ht y) f hf


end
end DiffusionLower.Revision20261203
