import DiffusionLower.CurrentManuscript.SmoothingSemigroup
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Gaussian variance addition identifies the actual densities and complete exact score fields. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem smoothedDensity_smoothed {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P]
    {s t : ℝ} (hs : 0≤s) (ht : 0<t) :
    smoothedDensity (smoothed P s) t=smoothedDensity P (s+t) := by
  let _ : IsProbabilityMeasure (smoothed P s) := isProbabilityMeasure_smoothed _ _
  have hst : 0<s+t := by linarith
  have hf := (wrapped_smoothedDensity_differentiable (smoothed P s) ht).continuous
  have hg := (wrapped_smoothedDensity_differentiable P hst).continuous
  have hh := smoothed_smoothed P hs ht.le
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity _ ht,Dense.PhysicalChannel.smoothed_eq_withDensity _ hst] at hh
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable).mp hh
  apply Measure.eq_of_ae_eq (μ:=volume) _ hf hg
  filter_upwards [hae] with x hx
  have hfn : 0≤smoothedDensity (smoothed P s) t x := integral_nonneg (fun y => (gaussianKernel_pos ht _).le)
  have hgn : 0≤smoothedDensity P (s+t) x := integral_nonneg (fun y => (gaussianKernel_pos hst _).le)
  exact (ENNReal.ofReal_eq_ofReal_iff hfn hgn).mp hx

theorem exactScore_smoothed {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P]
    {s t : ℝ} (hs : 0≤s) (ht : 0<t) :
    exactScore (smoothed P s) t=exactScore P (s+t) := by
  unfold exactScore
  rw [smoothedDensity_smoothed P hs ht]

end DiffusionLower.CurrentManuscript
