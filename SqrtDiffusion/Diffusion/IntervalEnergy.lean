import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Genuine cell-integral energy under only a second time moment -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Diffusion
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Both displayed cell integrals are genuine under the original continuity. -/
theorem intervalEnergy_integrable {v : ℝ → V} {s t : ℝ} (hst : s ≤ t)
    (hv : ContinuousOn v (Icc s t)) :
    IntervalIntegrable v volume s t ∧ IntervalIntegrable (fun u => ‖v u‖^2) volume s t :=
  ⟨hv.intervalIntegrable_of_Icc hst, (hv.norm.pow 2).intervalIntegrable_of_Icc hst⟩

/-- Integral Cauchy–Schwarz on a closed interval, including zero width. -/
theorem norm_intervalIntegral_sq_le [CompleteSpace V] {v : ℝ → V} {s t : ℝ} (hst : s ≤ t)
    (hv : ContinuousOn v (Icc s t)) :
    ‖∫ u in s..t, v u‖^2 ≤ (t-s)*(∫ u in s..t, ‖v u‖^2) := by
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have hfm : AEStronglyMeasurable (fun u => ‖v u‖) ν :=
    hv.norm.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hfi : Integrable (fun u => ‖v u‖^2) ν :=
    ((hv.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hf2 : MemLp (fun u => ‖v u‖) 2 ν := (memLp_two_iff_integrable_sq hfm).mpr hfi
  have hg2 : MemLp (fun _ : ℝ => (1:ℝ)) 2 ν := memLp_const 1
  have hμ : ν.real univ = t-s := by
    simp [ν, measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hst]
  have hraw := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun u => norm_nonneg (v u)))
    (Filter.Eventually.of_forall (fun _ : ℝ => (by norm_num : (0:ℝ) ≤ 1)))
    (by simpa using hf2) (by simpa using hg2)
  have hcs : (∫ u, ‖v u‖ ∂ν) ≤
      Real.sqrt (∫ u, ‖v u‖^2 ∂ν)*Real.sqrt (t-s) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      mul_one, hμ, ← Real.sqrt_eq_rpow] using hraw
  have hnorm : ‖∫ u in s..t, v u‖ ≤ Real.sqrt (∫ u, ‖v u‖^2 ∂ν)*Real.sqrt (t-s) := by
    have hh := norm_integral_le_integral_norm (μ := ν) v
    simpa only [ν, intervalIntegral.integral_of_le hst] using hh.trans hcs
  have he : 0 ≤ ∫ u, ‖v u‖^2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt he, Real.sq_sqrt (sub_nonneg.mpr hst)] at hs
  simpa only [ν, intervalIntegral.integral_of_le hst, mul_comm] using hs

end SqrtDiffusion.Diffusion
