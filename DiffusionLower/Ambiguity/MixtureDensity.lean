import DiffusionLower.Ambiguity.FiniteMixture
import SqrtDiffusion.Oracle.AffineGaussianDensity

/-!
# The actual physical mixture density and posterior averaging

This is a change of notation around the proved affine Gaussian density and
Jacobian from `SqrtDiffusion.Oracle.AffineGaussianDensity`. The smoothed law is
the actual Gaussian-noise experiment defined in `Model.Basic`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

theorem gaussianKernel_eq_affine {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : Euc d) :
    gaussianKernel d t (x - y) =
      SqrtDiffusion.Oracle.affineGaussianDensity (Real.sqrt t) y x := by
  have hc : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      (Real.sqrt t)⁻¹ ^ d * SqrtDiffusion.Channel.gaussianConstant (Fin d) := by
    rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.sqrt_mul (by positivity)]
    simp only [SqrtDiffusion.Channel.gaussianConstant, Fintype.card_fin, mul_pow, inv_mul_eq_div,
      inv_pow]
    ring
  unfold gaussianKernel SqrtDiffusion.Oracle.affineGaussianDensity
  rw [hc]
  simp only [Fintype.card_fin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, Real.sq_sqrt ht.le]
  congr 2
  ring

theorem smoothed_dirac_eq_withDensity {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc d) :
    smoothed (Measure.dirac y) t = volume.withDensity (fun x =>
      ENNReal.ofReal (gaussianKernel d t (x - y))) := by
  rw [smoothed_dirac, SqrtDiffusion.Oracle.gaussian_affine_eq_withDensity _
    (Real.sqrt_pos.mpr ht)]
  congr 1
  funext x
  rw [gaussianKernel_eq_affine ht]

namespace FiniteMixture

variable {ι : Type*} [Fintype ι] {d : ℕ} (P : FiniteMixture ι d)

theorem smoothed_prior_eq_sum (t : ℝ) :
    smoothed P.prior t =
      ∑ i, ENNReal.ofReal (P.weight i) • smoothed (Measure.dirac (P.atom i)) t := by
  classical
  let (i : ι) : IsFiniteMeasure (ENNReal.ofReal (P.weight i) • Measure.dirac (P.atom i)) :=
    Measure.smul_finite _ (by simp)
  have h (s : Finset ι) :
      smoothed (∑ i ∈ s, ENNReal.ofReal (P.weight i) • Measure.dirac (P.atom i)) t =
        ∑ i ∈ s, ENNReal.ofReal (P.weight i) • smoothed (Measure.dirac (P.atom i)) t := by
    induction s using Finset.induction_on with
    | empty => simp [smoothed, Measure.zero_prod]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      unfold smoothed at ih ⊢
      rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop), ih,
        Measure.prod_smul_left, Measure.map_smul _ (by fun_prop)]
  exact h Finset.univ

theorem smoothed_eq_withDensity {t : ℝ} (ht : 0 < t) :
    smoothed P.prior t = volume.withDensity (fun x => ENNReal.ofReal (P.density t x)) := by
  classical
  rw [P.smoothed_prior_eq_sum]
  simp_rw [smoothed_dirac_eq_withDensity ht]
  ext s hs
  rw [Measure.finsetSum_apply, withDensity_apply _ hs]
  simp only [Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
  simp_rw [density, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (P.weight_nonneg i) (gaussianKernel_pos ht _).le)]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [ENNReal.ofReal_mul (P.weight_nonneg i)]
    exact (lintegral_const_mul'' _ (by unfold gaussianKernel; fun_prop)).symm
  · intro i _
    unfold gaussianKernel
    fun_prop

/-- Posterior label averaging under the actual Gaussian-noise experiment.
The nonnegative form includes infinite test integrals, so no integrability
assumption is silently needed. -/
theorem lintegral_posteriorWeight_mul {t : ℝ} (ht : 0 < t) (i : ι)
    (f : Euc d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (P.posteriorWeight t x i) * f x ∂(smoothed P.prior t) =
      ENNReal.ofReal (P.weight i) * ∫⁻ x, f x ∂(smoothed (Measure.dirac (P.atom i)) t) := by
  rw [P.smoothed_eq_withDensity ht, smoothed_dirac_eq_withDensity ht,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold density gaussianKernel; fun_prop)
      (by unfold posteriorWeight density gaussianKernel; fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianKernel; fun_prop) hf,
    ← lintegral_const_mul' _ _]
  · apply lintegral_congr
    intro x
    have hD := (P.density_pos ht x).le
    have heq : P.density t x * P.posteriorWeight t x i =
        P.weight i * gaussianKernel d t (x - P.atom i) := by
      unfold posteriorWeight
      field_simp [(P.density_pos ht x).ne']
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hD, heq,
      ENNReal.ofReal_mul (P.weight_nonneg i), mul_assoc]
  · simp

theorem withDensity_posteriorWeight {t : ℝ} (ht : 0 < t) (i : ι) :
    (smoothed P.prior t).withDensity (fun x => ENNReal.ofReal (P.posteriorWeight t x i)) =
      ENNReal.ofReal (P.weight i) • smoothed (Measure.dirac (P.atom i)) t := by
  rw [P.smoothed_eq_withDensity ht, smoothed_dirac_eq_withDensity ht,
    ← withDensity_mul _ (by unfold density gaussianKernel; fun_prop)
      (by unfold posteriorWeight density gaussianKernel; fun_prop),
    ← withDensity_smul' _ _ (by simp)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (P.density_pos ht x).le,
    ← ENNReal.ofReal_mul (P.weight_nonneg i)]
  congr 1
  unfold posteriorWeight
  field_simp [(P.density_pos ht x).ne']

/-- Exact real/vector posterior averaging. Atomic integration has genuine
integrability; here the identity is also valid for nonintegrable test functions
with Lean's integral convention on both sides. -/
theorem integral_posteriorWeight_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {t : ℝ} (ht : 0 < t) (i : ι)
    (f : Euc d → F) :
    ∫ x, P.posteriorWeight t x i • f x ∂(smoothed P.prior t) =
      P.weight i • ∫ x, f x ∂(smoothed (Measure.dirac (P.atom i)) t) := by
  have hm : Measurable (fun x => ENNReal.ofReal (P.posteriorWeight t x i)) := by
    unfold posteriorWeight density gaussianKernel
    fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := smoothed P.prior t) hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f
  simp only [ENNReal.toReal_ofReal (P.posteriorWeight_nonneg ht _ i)] at h
  rw [P.withDensity_posteriorWeight ht i, integral_smul_measure,
    ENNReal.toReal_ofReal (P.weight_nonneg i)] at h
  exact h.symm

theorem integrable_posteriorWeight_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} (ht : 0 < t) (i : ι) (f : Euc d → F)
    (hf : Integrable f (smoothed (Measure.dirac (P.atom i)) t)) :
    Integrable (fun x => P.posteriorWeight t x i • f x) (smoothed P.prior t) := by
  have hm : Measurable (fun x => ENNReal.ofReal (P.posteriorWeight t x i)) := by
    unfold posteriorWeight density gaussianKernel
    fun_prop
  have hw : Integrable f ((smoothed P.prior t).withDensity
      (fun x => ENNReal.ofReal (P.posteriorWeight t x i))) := by
    rw [P.withDensity_posteriorWeight ht i]
    exact hf.smul_measure (by simp)
  have h := (integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hw
  simpa only [ENNReal.toReal_ofReal (P.posteriorWeight_nonneg ht _ i)] using h

end FiniteMixture

end
end DiffusionLower.Ambiguity
