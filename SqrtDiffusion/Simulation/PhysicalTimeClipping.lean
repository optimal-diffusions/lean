import SqrtDiffusion.Simulation.PhysicalTimeDeviation
import SqrtDiffusion.Simulation.PhysicalTimeMixture
import SqrtDiffusion.Simulation.NestedOneCoinClipping

/-!
# Physical shared-statistic clipping and positive-horizon fallback mass

These bounds use the literal full-seed shared statistic. The complement weight
is identified with actual executor rejection only through the positive-horizon
mixture theorem. Zero horizon remains the separate deterministic output law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

lemma measurable_seedStatistic (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (seedStatistic d m f eta alpha t gamma) :=
  (measurable_jointStatistic d m f hf eta alpha t gamma hg).comp
    (seedToJointProposal_preserving d m).measurable

/-- Analytic complement mass, before invoking the actual positive-time mixture. -/
theorem seed_rejectionMass_eq (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    (∫⁻ w, 1 - ENNReal.ofReal (acceptance (seedStatistic d m f eta alpha t gamma w))
      ∂seedLaw d m) =
      1 - ∫⁻ w, ENNReal.ofReal (acceptance (seedStatistic d m f eta alpha t gamma w))
        ∂seedLaw d m := by
  have hU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hA : Measurable (fun w => ENNReal.ofReal
      (acceptance (seedStatistic d m f eta alpha t gamma w))) :=
    (measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).ennreal_ofReal
  have hb (w : Seed d m) : ENNReal.ofReal (acceptance
      (seedStatistic d m f eta alpha t gamma w)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (OneCoin.acceptance_mem _).2
  have hfin : (∫⁻ w, ENNReal.ofReal (acceptance
      (seedStatistic d m f eta alpha t gamma w)) ∂seedLaw d m) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := 1) (by simp)
    calc
      _ ≤ ∫⁻ _ : Seed d m, (1 : ℝ≥0∞) ∂seedLaw d m := lintegral_mono hb
      _ = 1 := by simp
  rw [lintegral_sub hA hfin (Filter.Eventually.of_forall hb)]
  simp

variable (d m : ℕ) (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5)

include hf hb hp hfb heta halpha ht hg hsmall in
/-- The actual reused shared statistic pays the real-order clipping budget. -/
theorem seedStatistic_clipping_error_integral :
    let U := seedStatistic d m f eta alpha t gamma
    Integrable (fun w => (acceptance (U w) - U w + 1/2)^2) (seedLaw d m) ∧
    (∫ w, (acceptance (U w) - U w + 1/2)^2 ∂seedLaw d m) ≤ (2:ℝ)^(-p-2) := by
  let U := seedStatistic d m f eta alpha t gamma
  have hU : Measurable U := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hm := seedStatistic_sub_one_le_quarter d m f hf beta p hb hp hfb heta halpha t ht.1 ht.2 gamma hg hsmall
  have hp0 : 0 < p := by linarith
  have hIP : Integrable (fun w => |U w-1|^p) (seedLaw d m) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hm.1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hroot := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal p) (by positivity) ENNReal.ofReal_ne_top hm.1.aestronglyMeasurable
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at hroot
  have hnorm : lpNorm (fun w => U w-1) (ENNReal.ofReal p) (seedLaw d m) ≤ 1/4 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.2).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have hmoment : (∫ w, |U w-1|^p ∂seedLaw d m) ≤ (1/4:ℝ)^p := by
    have hh := Real.rpow_le_rpow lpNorm_nonneg hnorm hp0.le
    rw [hroot, ← Real.rpow_mul (integral_nonneg (fun w => by positivity)),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hh
    exact hh
  have hA : Measurable (fun w => acceptance (U w)) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  have hIE : Integrable (fun w => (acceptance (U w)-U w+1/2)^2) (seedLaw d m) := by
    apply Integrable.mono' (hIP.const_mul ((2:ℝ)^(p-2)))
      (((hA.sub hU).add_const (1/2)).pow_const 2).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact acceptance_error_sq_le (U w) p hp
  refine ⟨hIE, ?_⟩
  calc
    _ ≤ ∫ w, (2:ℝ)^(p-2) * |U w-1|^p ∂seedLaw d m :=
      integral_mono hIE (hIP.const_mul _) (fun w => acceptance_error_sq_le (U w) p hp)
    _ = (2:ℝ)^(p-2) * ∫ w, |U w-1|^p ∂seedLaw d m := integral_const_mul _ _
    _ ≤ (2:ℝ)^(p-2) * (1/4:ℝ)^p := mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = (2:ℝ)^(-p-2) := by
      have hquarter : (1/4:ℝ) = (2:ℝ)^(-2:ℝ) := by norm_num [Real.rpow_neg,Real.rpow_two]
      rw [hquarter, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring

include hf hb hp hfb heta halpha ht hg hsmall in
/-- The analytic full-seed complement acceptance mass is at least one quarter. -/
theorem seedStatistic_rejectionMass_ge :
    ENNReal.ofReal (1/4:ℝ) ≤
      ∫⁻ w, 1 - ENNReal.ofReal (acceptance (seedStatistic d m f eta alpha t gamma w))
        ∂seedLaw d m := by
  let U := seedStatistic d m f eta alpha t gamma
  have hU : Measurable U := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hm := seedStatistic_sub_one_le_quarter d m f hf beta p hb hp hfb heta halpha t ht.1 ht.2 gamma hg hsmall
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hIL : Integrable (fun w => |U w-1|) (seedLaw d m) := (hm.1.integrable hp1).abs
  have hnorm1 : eLpNorm (fun w => U w-1) 1 (seedLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp1).trans hm.2
  have hmeanL : (∫ w, |U w-1| ∂seedLaw d m) ≤ 1/4 := by
    have hb := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm1).trans_eq
      (ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4))
    rw [toReal_eLpNorm,lpNorm_one_eq_integral_norm (hU.sub_const 1).aestronglyMeasurable] at hb
    simpa only [Real.norm_eq_abs] using hb
  have hA : Measurable (fun w => acceptance (U w)) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  have hIA : Integrable (fun w => acceptance (U w)) (seedLaw d m) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hA.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_of_nonneg (acceptance_mem _).1]
    exact (acceptance_mem _).2
  have hmeanA : (∫ w, acceptance (U w) ∂seedLaw d m) ≤ 3/4 := by
    have hb := integral_mono hIA ((integrable_const (1/2:ℝ)).add hIL)
      (fun w => acceptance_le_half_add_abs (U w))
    simp only [Pi.add_apply] at hb
    rw [integral_add (integrable_const (1/2:ℝ)) hIL,integral_const] at hb
    simp at hb
    linarith
  have hmass : (∫⁻ w, ENNReal.ofReal (acceptance (seedStatistic d m f eta alpha t gamma w)) ∂seedLaw d m) ≤
      ENNReal.ofReal (3/4:ℝ) := by
    change (∫⁻ w, ENNReal.ofReal (acceptance (U w)) ∂seedLaw d m) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hIA (Filter.Eventually.of_forall fun w => (acceptance_mem (U w)).1)]
    exact ENNReal.ofReal_le_ofReal hmeanA
  rw [seed_rejectionMass_eq d m f hf eta alpha t gamma hg]
  have hb := tsub_le_tsub_left hmass (1:ℝ≥0∞)
  have hnum : (1:ℝ≥0∞) - ENNReal.ofReal (3/4:ℝ) = ENNReal.ofReal (1/4:ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 3/4)]
    norm_num
  rwa [hnum] at hb

include hf hb hp hfb heta halpha ht hg hsmall in
/-- For positive horizon, the executed output dominates its Gaussian fallback. -/
theorem outputLaw_ge_quarter_reference (ht0 : 0 < t) :
    ENNReal.ofReal (1/4:ℝ) • referenceLaw d eta alpha gamma 0 t (gamma 0) ≤
      outputLaw d m f eta alpha t gamma := by
  have hm := seedStatistic_rejectionMass_ge d m f hf beta p hb hp hfb heta halpha
    t ht gamma hg hsmall
  rw [outputLaw_mixture d m f hf eta alpha t ht0 gamma hg]
  intro s
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  exact (mul_le_mul_left hm _).trans (le_add_left le_rfl)

/-- A concrete physical budget implies the already proved small-moment gate. -/
theorem momentFactor_le_fifth_of_budget {eta H beta p : ℝ} (heta : 0 < eta)
    (hH : 0 ≤ H) (hb : 0 ≤ beta) (hp : 2 ≤ p)
    (hrp : beta^2*H/eta*p ≤ 1/50) : momentFactor eta H beta p ≤ 1/5 := by
  have hA : 0 ≤ beta^2*H/eta := by positivity
  have he : (momentFactor eta H beta p)^2 = 2*(beta^2*H/eta)*(p-1) := by
    unfold momentFactor
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*H/eta),
      Real.sq_sqrt (by linarith : 0 ≤ p-1)]
    ring
  have hn := momentFactor_nonneg (eta := eta) (H := H) (p := p) hb
  nlinarith

end SqrtDiffusion.Simulation.PhysicalTime
