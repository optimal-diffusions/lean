import SqrtDiffusion.Simulation.NestedOneCoinMoments
import SqrtDiffusion.Simulation.ClippingError

noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

theorem clipTwo_shift (u : ℝ) : clipTwo (2*u-1) = 2*acceptance u := by
  by_cases h0 : u ≤ 1/2
  · have hv : 2*u-1 ≤ 0 := by linarith
    have hw : u-1/2 ≤ 0 := by linarith
    simp only [clipTwo,acceptance,max_eq_left hv,max_eq_left hw]
    norm_num
  · by_cases h1 : u ≤ 3/2
    · have hv0 : 0 ≤ 2*u-1 := by linarith
      have hv2 : 2*u-1 ≤ 2 := by linarith
      have hw0 : 0 ≤ u-1/2 := by linarith
      have hw1 : u-1/2 ≤ 1 := by linarith
      simp only [clipTwo,acceptance,max_eq_right hv0,max_eq_right hw0,
        min_eq_right hv2,min_eq_right hw1]
      ring
    · have hv0 : 0 ≤ 2*u-1 := by linarith
      have hv2 : 2 ≤ 2*u-1 := by linarith
      have hw0 : 0 ≤ u-1/2 := by linarith
      have hw1 : 1 ≤ u-1/2 := by linarith
      simp only [clipTwo,acceptance,max_eq_right hv0,max_eq_right hw0,
        min_eq_left hv2,min_eq_left hw1]
      norm_num

/-- The v3 half-shift clipping error has the manuscript's real-order squared-tail bound. -/
theorem acceptance_error_sq_le (u p : ℝ) (hp : 2 ≤ p) :
    (acceptance u - u + 1/2)^2 ≤ (2:ℝ)^(p-2) * |u-1|^p := by
  have h := clipTwo_error_le_rpow (2*u-1) (p/2) (by linarith)
  rw [clipTwo_shift] at h
  have he : |2*acceptance u - (2*u-1)| = 2*|acceptance u-u+1/2| := by
    rw [show 2*acceptance u - (2*u-1) = 2*(acceptance u-u+1/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hv : |2*u-1-1| = 2*|u-1| := by
    rw [show 2*u-1-1 = 2*(u-1) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [he,hv] at h
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ 2*|acceptance u-u+1/2|) h
  have hr : ((2*|u-1|)^(p/2))^2 = (2:ℝ)^p * |u-1|^p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show p/2*2=p by ring,
      Real.mul_rpow (by norm_num) (abs_nonneg _)]
  have htwo : (2:ℝ)^p = 4 * (2:ℝ)^(p-2) := by
    rw [show p = (p-2)+2 by ring, Real.rpow_add (by norm_num)]
    norm_num [Real.rpow_two]
    ring
  have habs : |acceptance u-u+1/2|^2 = (acceptance u-u+1/2)^2 := sq_abs _
  rw [htwo] at hr
  have hs' : (2*|acceptance u-u+1/2|)^2 ≤ ((2*|u-1|)^(p/2))^2 := by
    simpa only [pow_two, Real.rpow_eq_pow] using hs
  rw [hr,mul_pow,habs] at hs'
  nlinarith only [hs']
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Actual shared-statistic clipping error pays the real-order exponentially small L2 budget. -/
theorem statistic_clipping_error_integral (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    let U := statistic d m f eta t x
    Integrable (fun w => (acceptance (U w) - U w + 1/2)^2) (skeletonLaw d m) ∧
    (∫ w, (acceptance (U w) - U w + 1/2)^2 ∂skeletonLaw d m) ≤ (2:ℝ)^(-p-2) := by
  let U := statistic d m f eta t x
  have hU : Measurable U := measurable_statistic d m f hf eta t x
  have hm := statistic_centered_memLp_of_rp d f hf eta H p β heta hp hβ hbound hrp x m t ht
  have hp0 : 0 < p := by linarith
  have hIP : Integrable (fun w => |U w-1|^p) (skeletonLaw d m) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hm.1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hroot := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal p) (by positivity) ENNReal.ofReal_ne_top hm.1.aestronglyMeasurable
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at hroot
  have hnorm : lpNorm (fun w => U w-1) (ENNReal.ofReal p) (skeletonLaw d m) ≤ 1/4 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.2.1).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have hmoment : (∫ w, |U w-1|^p ∂skeletonLaw d m) ≤ (1/4:ℝ)^p := by
    have hh := Real.rpow_le_rpow lpNorm_nonneg hnorm hp0.le
    rw [hroot, ← Real.rpow_mul (integral_nonneg (fun w => by positivity)),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hh
    exact hh
  have hA : Measurable (fun w => acceptance (U w)) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  have hIE : Integrable (fun w => (acceptance (U w)-U w+1/2)^2) (skeletonLaw d m) := by
    apply Integrable.mono' (hIP.const_mul ((2:ℝ)^(p-2)))
      (((hA.sub hU).add_const (1/2)).pow_const 2).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact acceptance_error_sq_le (U w) p hp
  refine ⟨hIE, ?_⟩
  calc
    _ ≤ ∫ w, (2:ℝ)^(p-2) * |U w-1|^p ∂skeletonLaw d m :=
      integral_mono hIE (hIP.const_mul _) (fun w => acceptance_error_sq_le (U w) p hp)
    _ = (2:ℝ)^(p-2) * ∫ w, |U w-1|^p ∂skeletonLaw d m := integral_const_mul _ _
    _ ≤ (2:ℝ)^(p-2) * (1/4:ℝ)^p := mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = (2:ℝ)^(-p-2) := by
      have hquarter : (1/4:ℝ) = (2:ℝ)^(-2:ℝ) := by norm_num [Real.rpow_neg,Real.rpow_two]
      rw [hquarter, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem acceptance_le_half_add_abs (u : ℝ) : acceptance u ≤ 1/2 + |u-1| := by
  apply (min_le_right _ _).trans
  apply max_le
  · positivity
  · linarith [le_abs_self (u-1)]

/-- The literal one-coin fallback mass is at least one quarter under the actual moment gate. -/
theorem statistic_rejectionMass_ge (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    ENNReal.ofReal (1/4:ℝ) ≤
      ∫⁻ w, 1 - ENNReal.ofReal (acceptWeight d m f eta t x w) ∂skeletonLaw d m := by
  let U := statistic d m f eta t x
  have hU : Measurable U := measurable_statistic d m f hf eta t x
  have hm := statistic_centered_memLp_of_rp d f hf eta H p β heta hp hβ hbound hrp x m t ht
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hIL : Integrable (fun w => |U w-1|) (skeletonLaw d m) := (hm.1.integrable hp1).abs
  have hnorm1 : eLpNorm (fun w => U w-1) 1 (skeletonLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp1).trans hm.2.1
  have hmeanL : (∫ w, |U w-1| ∂skeletonLaw d m) ≤ 1/4 := by
    have hb := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm1).trans_eq
      (ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4))
    rw [toReal_eLpNorm,lpNorm_one_eq_integral_norm (hU.sub_const 1).aestronglyMeasurable] at hb
    simpa only [Real.norm_eq_abs] using hb
  have hA : Measurable (fun w => acceptance (U w)) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  have hIA : Integrable (fun w => acceptance (U w)) (skeletonLaw d m) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hA.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_of_nonneg (acceptance_mem _).1]
    exact (acceptance_mem _).2
  have hmeanA : (∫ w, acceptance (U w) ∂skeletonLaw d m) ≤ 3/4 := by
    have hb := integral_mono hIA ((integrable_const (1/2:ℝ)).add hIL)
      (fun w => acceptance_le_half_add_abs (U w))
    simp only [Pi.add_apply] at hb
    rw [integral_add (integrable_const (1/2:ℝ)) hIL,integral_const] at hb
    simp at hb
    linarith
  have hmass : (∫⁻ w, ENNReal.ofReal (acceptWeight d m f eta t x w) ∂skeletonLaw d m) ≤
      ENNReal.ofReal (3/4:ℝ) := by
    change (∫⁻ w, ENNReal.ofReal (acceptance (U w)) ∂skeletonLaw d m) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hIA (Filter.Eventually.of_forall fun w => (acceptance_mem (U w)).1)]
    exact ENNReal.ofReal_le_ofReal hmeanA
  rw [rejectionMass_eq d m f hf eta t x]
  have hb := tsub_le_tsub_left hmass (1:ℝ≥0∞)
  have hnum : (1:ℝ≥0∞) - ENNReal.ofReal (3/4:ℝ) = ENNReal.ofReal (1/4:ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 3/4)]
    norm_num
  rwa [hnum] at hb
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The actual one-coin output dominates one quarter of its independent Gaussian fallback law. -/
theorem outputLaw_ge_quarter_fallback (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) H) (ht0 : 0 < t) :
    ENNReal.ofReal (1/4:ℝ) • fallbackLaw d eta t x ≤ outputLaw d m f eta t x := by
  have hm := statistic_rejectionMass_ge d f hf eta H p β heta hp hβ hbound hrp x m t ht
  rw [outputLaw_mixture d m f hf eta t ht0 x]
  intro s
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  exact (mul_le_mul_left hm _).trans (le_add_left le_rfl)
end SqrtDiffusion.Simulation.OneCoin
