import DiffusionLower.Cloud.ShrunkBallTests
import DiffusionLower.Cloud.BallDilationLimit
import DiffusionLower.Cloud.GaussianDilationEnergy
import DiffusionLower.Cloud.Posterior

/-!
# The literal posterior Poincare inequality for differentiable finite-energy tests

The original function need only be differentiable. Smooth approximation,
ordinary weak derivatives and the conditioning-boundary extension are all
constructed in the imported analytic modules. The constant remains exactly
sigma squared, and the actual posterior coefficient is t/(1+t).
-/

open MeasureTheory ProbabilityTheory Metric InnerProductSpace Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

private theorem variance_dilated_le {σ R a : ℝ} [NeZero m]
    (hσ : 0 < σ) (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    (c : Euc m) {f : Euc m → ℝ} (hf : Differentiable ℝ f)
    (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2) (ballCond c σ R)) :
    ProbabilityTheory.variance (fun x => f (a • x)) (ballCond c σ R) ≤
      σ ^ 2 * (a ^ 2 * (a ^ m)⁻¹ *
        Real.exp ((a⁻¹ - 1) * R * ‖c‖ / σ ^ 2) *
        ∫ x, ‖gradient f x‖ ^ 2 ∂ballCond c σ R) := by
  let μ := ballCond c σ R
  let := isProbabilityMeasure_ballCond hσ hR c
  let u := shrunkTest R a hR ha ha1 f
  obtain ⟨C, hC, hdom⟩ := ballCond_le_volume hσ hR c
  have hP (g : Euc m → ℝ) (hg : OAI.LeanBlast.KLS.IsTestFunction g) :
      ProbabilityTheory.variance g μ ≤ σ ^ 2 * ∫ x, ‖gradient g x‖ ^ 2 ∂μ := by
    rw [ProbabilityTheory.variance_eq_integral hg.continuous.measurable.aemeasurable]
    exact variance_le_ballCond hσ hR c hg
  have hu := poincare_of_compact_differentiable μ hC hdom (σ ^ 2) hP
    (differentiable_shrunkTest hR ha ha1 hf)
    (hasCompactSupport_shrunkTest hR ha ha1 f)
    (memLp_gradient_shrunkTest hσ hR ha ha1 c hf henergy)
  have hmem : ∀ᵐ x ∂μ, x ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  have hvar : ProbabilityTheory.variance u μ =
      ProbabilityTheory.variance (fun x => f (a • x)) μ := by
    apply ProbabilityTheory.variance_congr
    filter_upwards [hmem] with x hx
    exact (shrunkTest_eventuallyEq hR ha ha1 f hx).eq_of_nhds
  have hgrad : (∫ x, ‖gradient u x‖ ^ 2 ∂μ) =
      ∫ x, ‖a • gradient f (a • x)‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with x hx
    rw [gradient_shrunkTest_on_ball hR ha ha1 hf hx]
  have hb := (ballCond_dilation_energy hσ hR ha ha1.le c f henergy).2
  calc
    ProbabilityTheory.variance (fun x => f (a • x)) μ = ProbabilityTheory.variance u μ := hvar.symm
    _ ≤ σ ^ 2 * ∫ x, ‖gradient u x‖ ^ 2 ∂μ := hu
    _ = σ ^ 2 * ∫ x, ‖a • gradient f (a • x)‖ ^ 2 ∂μ := by rw [hgrad]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg σ)

/-- Differentiable finite-energy Poincare on the actual conditioned Gaussian.
Square integrability of the original function is a conclusion. -/
theorem variance_le_ballCond_differentiable {σ R : ℝ} [NeZero m]
    (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ}
    (hf : Differentiable ℝ f)
    (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2) (ballCond c σ R)) :
    MemLp f 2 (ballCond c σ R) ∧
      ProbabilityTheory.variance f (ballCond c σ R) ≤
        σ ^ 2 * ∫ y, ‖gradient f y‖ ^ 2 ∂ballCond c σ R := by
  refine ⟨memLp_continuous_ballCond hσ hR c hf.continuous, ?_⟩
  have hvar := variance_dilation_tendsto hσ hR c hf.continuous
    (fun n => (inwardScale_pos n).le) (fun n => (inwardScale_lt_one n).le)
    tendsto_inwardScale
  have hinv := tendsto_inwardScale.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hprefactor : Tendsto
      (fun n => inwardScale n ^ 2 * (inwardScale n ^ m)⁻¹ *
        Real.exp (((inwardScale n)⁻¹ - 1) * R * ‖c‖ / σ ^ 2)) atTop (𝓝 1) := by
    have hlog := (((hinv.sub_const 1).mul_const R).mul_const ‖c‖).div_const (σ ^ 2)
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
    have h := ((tendsto_inwardScale.pow 2).mul
      ((tendsto_inwardScale.pow m).inv₀ (by simp))).mul
      hexp
    simpa using h
  have hrhs := (hprefactor.mul_const
    (∫ y, ‖gradient f y‖ ^ 2 ∂ballCond c σ R)).const_mul (σ ^ 2)
  simp only [one_mul] at hrhs
  exact le_of_tendsto_of_tendsto' hvar hrhs (fun n =>
    variance_dilated_le hσ hR (inwardScale_pos n) (inwardScale_lt_one n) c hf henergy)

/-- Literal frozen `eq:posterior-poincare`, for every differentiable real test
with genuine finite energy, at every positive noise variance and query point. -/
theorem variance_le_posterior_differentiable {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m)
    (x : Euc m) {f : Euc m → ℝ} (hf : Differentiable ℝ f)
    (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2) (posterior m t x)) :
    MemLp f 2 (posterior m t x) ∧
      ProbabilityTheory.variance f (posterior m t x) ≤
        (t / (1 + t)) * ∫ y, ‖gradient f y‖ ^ 2 ∂posterior m t x := by
  let : NeZero m := ⟨by omega⟩
  rw [posterior_eq_ballCond ht hm x] at henergy ⊢
  rw [← postScale_sq ht]
  apply variance_le_ballCond_differentiable (postScale_pos ht) ?_ (postCenter t x) hf henergy
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  positivity

end
end DiffusionLower.Cloud
