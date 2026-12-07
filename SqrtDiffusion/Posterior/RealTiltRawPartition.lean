import SqrtDiffusion.Probability.Jeffreys
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # Actual real exponential tilts and a raw-partition Jeffreys bound

The doubled raw exponential moment supplies integrability under the tilt and
both finite KL divergences. No normalized L2 or Hellinger bound is used as a
reverse-KL premise. All measures and divergences are the existing Mathlib objects.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A first exponential is dominated by one plus the doubled exponential. -/
theorem exp_le_one_add_exp_two_mul (x : ℝ) :
    Real.exp x ≤ 1 + Real.exp (2*x) := by
  by_cases hx : 0 ≤ x
  · have := Real.exp_le_exp.mpr (show x ≤ 2*x by linarith)
    linarith [Real.exp_pos (2*x)]
  · have := Real.exp_le_one_iff.mpr (le_of_not_ge hx)
    linarith [Real.exp_pos (2*x)]

/-- Weighted exponent integrability requires no absolute exponential moment. -/
theorem abs_mul_exp_le_one_add_exp_two_mul (x : ℝ) :
    |x| * Real.exp x ≤ 1 + Real.exp (2*x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos x).le
    have he : Real.exp x * Real.exp x = Real.exp (2*x) := by rw [← Real.exp_add]; congr 1; ring
    rw [he] at h
    nlinarith [Real.exp_pos x]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    rw [he] at h
    nlinarith [Real.exp_pos x,Real.exp_pos (2*x)]

/-- The doubled raw moment supplies the partition and the two tilted integrability facts. -/
theorem integrable_real_tilt_of_double {f : Ω → ℝ} (hf : Measurable f)
    (h2 : Integrable (fun x => Real.exp (2*f x)) μ) :
    Integrable (fun x => Real.exp (f x)) μ ∧
      Integrable f (μ.tilted f) ∧ Integrable (fun x => Real.exp (f x)) (μ.tilted f) := by
  have hdom := (integrable_const (1:ℝ)).add h2
  have he : Integrable (fun x => Real.exp (f x)) μ :=
    hdom.mono' hf.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_le_one_add_exp_two_mul _)
  refine ⟨he, (integrable_tilted_iff he f).2 ?_,
    (integrable_tilted_iff he (fun x => Real.exp (f x))).2 ?_⟩
  · apply hdom.mono' (hf.exp.mul hf).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.exp (f x) * f x‖ ≤ 1 + Real.exp (2*f x)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact abs_mul_exp_le_one_add_exp_two_mul _
  · convert h2 using 1
    funext x
    simp only [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring

/-- Jensen's real log-partition inequality, with both actual integrability premises. -/
theorem integral_le_log_exp_integral {f : Ω → ℝ} (hf : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) μ) :
    (∫ x, f x ∂μ) ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
  set Z := ∫ x, Real.exp (f x) ∂μ with hZ
  have hZpos : 0 < Z := integral_exp_pos he
  have hp (x : Ω) : f x - Real.log Z + 1 ≤ Real.exp (f x) / Z := by
    have h := Real.add_one_le_exp (f x - Real.log Z)
    rwa [Real.exp_sub, Real.exp_log hZpos] at h
  have h := integral_mono ((hf.sub (integrable_const _)).add (integrable_const _))
    (he.div_const Z) hp
  change (∫ x, (f x-Real.log Z)+1 ∂μ) ≤ (∫ x, Real.exp (f x)/Z ∂μ) at h
  rw [integral_add (f := fun x => f x-Real.log Z) (hf.sub (integrable_const _)) (integrable_const _),
    integral_sub hf (integrable_const _), integral_div] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  rw [← hZ,div_self hZpos.ne'] at h
  linarith

/-- Integrability under both laws proves both KL terms finite. -/
theorem jeffreysDiv_real_tilt_ne_top {f : Ω → ℝ} (hf : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) μ) (ht : Integrable f (μ.tilted f)) :
    jeffreysDiv μ (μ.tilted f) ≠ ∞ := by
  let := isProbabilityMeasure_tilted he
  have hself : Integrable (llr μ μ) μ := (integrable_const (0:ℝ)).congr (llr_self μ).symm
  have hr := integrable_llr_tilted_right (Measure.AbsolutelyContinuous.refl μ) hf hself he
  have hllr : llr (μ.tilted f) μ =ᵐ[μ] fun x => f x - Real.log (∫ y, Real.exp (f y) ∂μ) := by
    filter_upwards [llr_tilted_left (Measure.AbsolutelyContinuous.refl μ) he hf.aestronglyMeasurable.aemeasurable,
      llr_self μ] with x hx hs
    simpa only [hs,Pi.zero_apply,add_zero] using hx
  have hl : Integrable (llr (μ.tilted f) μ) (μ.tilted f) :=
    (ht.sub (integrable_const _)).congr ((tilted_absolutelyContinuous μ f).ae_eq hllr).symm
  exact (jeffreysDiv_ne_top_iff _ _).2
    ⟨klDiv_ne_top_iff.mpr ⟨absolutelyContinuous_tilted he,hr⟩,
      klDiv_ne_top_iff.mpr ⟨tilted_absolutelyContinuous μ f,hl⟩⟩

/-- The actual finite Jeffreys sum is the difference of the two exponent means. -/
theorem toReal_jeffreysDiv_real_tilt {f : Ω → ℝ} (hf : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) μ) (ht : Integrable f (μ.tilted f)) :
    (jeffreysDiv μ (μ.tilted f)).toReal = (∫ x, f x ∂μ.tilted f) - ∫ x, f x ∂μ := by
  let := isProbabilityMeasure_tilted he
  have hllr : llr μ (μ.tilted f) =ᵐ[μ] fun x => -f x + Real.log (∫ y, Real.exp (f y) ∂μ) := by
    filter_upwards [llr_tilted_right (Measure.AbsolutelyContinuous.refl μ) he,
      llr_self μ] with x hx hs
    simpa only [hs,Pi.zero_apply,add_zero] using hx
  rw [toReal_jeffreysDiv_eq_integral_llr_sub _ _ (jeffreysDiv_real_tilt_ne_top hf he ht),
    integral_congr_ae hllr,integral_congr_ae ((tilted_absolutelyContinuous μ f).ae_eq hllr),
    integral_add (f := fun x => -f x) hf.neg (integrable_const _),
    integral_add (f := fun x => -f x) ht.neg (integrable_const _)]
  simp only [integral_neg,integral_const,probReal_univ,smul_eq_mul,one_mul]
  ring

/-- A doubled raw partition, rather than Hellinger, controls the finite Jeffreys sum. -/
theorem jeffreysDiv_real_tilt_le_raw_partition {f : Ω → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) (h2 : Integrable (fun x => Real.exp (2*f x)) μ) :
    jeffreysDiv μ (μ.tilted f) ≠ ∞ ∧
      (jeffreysDiv μ (μ.tilted f)).toReal ≤
        Real.log (∫ x, Real.exp (2*f x) ∂μ) - 2*∫ x, f x ∂μ := by
  obtain ⟨he,ht,het⟩ := integrable_real_tilt_of_double hfm h2
  let := isProbabilityMeasure_tilted he
  refine ⟨jeffreysDiv_real_tilt_ne_top hf he ht, ?_⟩
  have hbase := integral_le_log_exp_integral hf he
  have htilt := integral_le_log_exp_integral ht het
  rw [integral_exp_tilted] at htilt
  have hfun : (fun x => Real.exp ((f+f) x)) = fun x => Real.exp (2*f x) := by
    funext x
    simp only [Pi.add_apply,two_mul]
  rw [hfun,Real.log_div (integral_exp_pos h2).ne' (integral_exp_pos he).ne'] at htilt
  rw [toReal_jeffreysDiv_real_tilt hf he ht]
  linarith

end SqrtDiffusion.Posterior
