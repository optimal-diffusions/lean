import DiffusionLower.Revision20261203.LogUniformCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Log-uniform convolution kernel

The actual continuous tail density is obtained by integrating a translated
kernel against b dy/y on a positive compact interval. This module differentiates
that integral and connects the derivative to the posterior-energy identities.
It does not assume a posterior formula as an axiom.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace DiffusionLower.Revision20261203

/-- The (unnormalized) convolution of the kernel with b dy/y on [a,B]. -/
noncomputable def logUniformTail (k : ℝ → ℝ) (a B b x : ℝ) : ℝ :=
  b * ∫ y in a..B, k (x-y) / y

theorem logUniform_mass {a B b : ℝ} (ha : 0 < a) (hB : 0 < B) :
    (∫ y in a..B, b / y) = b * Real.log (B / a) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hB]
  rw [div_eq_mul_inv]

theorem logUniform_second_moment {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    (∫ y in a..B, y ^ 2 * (b / y)) = b * (B ^ 2 - a ^ 2) / 2 := by
  calc
    _ = ∫ y in a..B, b * y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hab] at hy
      field_simp [(ha.trans_le hy.1).ne']
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem logUniform_intervalIntegrable {k : ℝ → ℝ} {a B : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hk : Continuous k) (x : ℝ) :
    IntervalIntegrable (fun y => k (x-y) / y) volume a B := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact (hk.comp (continuous_const.sub continuous_id)).continuousOn.div
    continuousOn_id (fun y hy => (ha.trans_le hy.1).ne')

/-- Differentiation underneath the actual compact tail integral. The local
dominating function is derived from continuity of the kernel derivative. -/
theorem logUniformTail_hasDerivAt {k kp : ℝ → ℝ} {a B b : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hk : ∀ x, HasDerivAt k (kp x) x)
    (hkp : Continuous kp) (x : ℝ) :
    HasDerivAt (logUniformTail k a B b) (logUniformTail kp a B b x) x := by
  have hkC : Continuous k := continuous_iff_continuousAt.2 (fun z => (hk z).continuousAt)
  have hCpt : IsCompact (Icc (x - 1 - B) (x + 1 - a)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hkp.continuousOn
  have hN : Ioo (x - 1) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hD : IntervalIntegrable (fun y => kp (x-y) / y) volume a B ∧
      HasDerivAt (fun z : ℝ => ∫ y in a..B, k (z-y) / y)
        (∫ y in a..B, kp (x-y) / y) x :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun z y => k (z-y) / y) (F' := fun z y => kp (z-y) / y)
    (bound := fun _ => |C| / a) hN
    (Eventually.of_forall (fun z => by
      apply Measurable.aestronglyMeasurable
      exact (hkC.measurable.comp (measurable_const.sub measurable_id)).div measurable_id))
    (logUniform_intervalIntegrable ha hab hkC x)
    (by apply Measurable.aestronglyMeasurable
        exact (hkp.measurable.comp (measurable_const.sub measurable_id)).div measurable_id)
    (Eventually.of_forall (fun y hy z hz => by
      rw [uIoc_of_le hab] at hy
      have hya : a ≤ y := hy.1.le
      have hy0 : 0 < y := ha.trans_le hya
      have hzI : z - y ∈ Icc (x - 1 - B) (x + 1 - a) :=
        ⟨by linarith [hz.1, hy.2], by linarith [hz.2, hya]⟩
      rw [norm_div, Real.norm_of_nonneg hy0.le]
      exact (div_le_div_of_nonneg_right ((hC _ hzI).trans (le_abs_self C)) hy0.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) ha hya)))
    (intervalIntegrable_const)
    (Eventually.of_forall (fun y _ z _ => by
      simpa using ((hk (z-y)).comp z ((hasDerivAt_id z).sub_const y)).div_const y))
  exact hD.2.const_mul b

theorem logUniformTail_nonneg {k : ℝ → ℝ} {a B b x : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hk : ∀ z, 0 ≤ k z) :
    0 ≤ logUniformTail k a B b x := by
  unfold logUniformTail
  apply mul_nonneg hb
  apply intervalIntegral.integral_nonneg hab
  exact fun y hy => div_nonneg (hk _) (ha.trans_le hy.1).le

/-- Unit mass of a nonnegative kernel bounds its coverage of the translated
tail interval. The reflection in x-y is accounted for. -/
theorem logUniform_shift_integral_le_one {k : ℝ → ℝ} {a B : ℝ}
    (hab : a ≤ B) (hk : Integrable k) (hk0 : ∀ x, 0 ≤ k x) (hMass : (∫ x, k x) = 1)
    (x : ℝ) : (∫ y in a..B, k (x-y)) ≤ 1 := by
  rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_of_le (by linarith)]
  exact (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hk0) hk).trans_eq hMass

/-- The shifted score difference has the sign and one-sided derivative bound
needed by the ambient tail construction. -/
theorem score_translate_gap {score slope : ℝ → ℝ} {t : ℝ}
    (hderiv : ∀ x, HasDerivAt score (slope x) x)
    (hs0 : ∀ x, slope x ≤ 0) (hs1 : ∀ x, -(1 / t) ≤ slope x)
    (x y : ℝ) (hy : 0 ≤ y) :
    0 ≤ score (x-y) - score x ∧ score (x-y) - score x ≤ y / t := by
  have hAnti : Antitone score := antitone_of_deriv_nonpos (fun z => (hderiv z).differentiableAt)
    (fun z => by rw [(hderiv z).deriv]; exact hs0 z)
  have hAdd (z : ℝ) : HasDerivAt (fun u : ℝ => score u + (1 / t) * u)
      (slope z + 1 / t) z := by
    have hmul : HasDerivAt (fun u : ℝ => (1 / t) * u) (1 / t) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (1 / t)
    exact (hderiv z).fun_add hmul
  have hMono := monotone_of_hasDerivAt_nonneg hAdd (fun z => by
    change 0 ≤ slope z + 1 / t
    linarith [hs1 z])
  refine ⟨sub_nonneg.mpr (hAnti (by linarith)), ?_⟩
  have h := hMono (show x-y ≤ x by linarith)
  have hEq : (1 / t) * y = y / t := by ring
  linarith

end DiffusionLower.Revision20261203
