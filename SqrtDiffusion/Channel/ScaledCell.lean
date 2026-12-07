import SqrtDiffusion.Channel.GaussianCellRestriction
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma gaussian_scaled_cell_jensen (ν : Measure E) [IsProbabilityMeasure ν]
    (a : ℝ) (c z : E) {r : ℝ} (hr : 0 ≤ r) (hball : ∀ᵐ x ∂ν, ‖x-c‖ ≤ r) :
    Real.exp (-(‖z-∫ x, a•x ∂ν‖^2+(|a| * r)^2)/2) ≤ ∫ x, quadraticWeight a z x ∂ν := by
  let ρ := ν.map (fun x => a•x)
  have hm : Measurable (fun x : E => a•x) := by fun_prop
  have : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have hb : ∀ᵐ y ∂ρ, ‖y-a•c‖ ≤ |a| * r := by
    rw [ae_map_iff hm.aemeasurable (by exact measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [hball] with x hx
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have hl := memLp_of_ae_ball ρ (a•c) (|a| * r) hb 2
  have hj := gaussian_convolution_jensen ρ hl z
  have hv := integral_centered_sq_le_ball ρ (a•c) (mul_nonneg (abs_nonneg a) hr) hb
  have he : Real.exp (-(‖z-∫ y, y ∂ρ‖^2+(|a| * r)^2)/2) ≤
      ∫ y, Real.exp (-‖z-y‖^2/2) ∂ρ := (Real.exp_le_exp.mpr (by linarith)).trans hj
  dsimp [ρ] at he
  rw [integral_map hm.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)] at he
  exact he
lemma quadraticNormalizer_scaled_cond_lower (μ : Measure E) [IsProbabilityMeasure μ]
    (A : Set E) (hA : MeasurableSet A) (hp : μ A ≠ 0) (a : ℝ) (c z : E) {r : ℝ}
    (hr : 0 ≤ r) (hball : ∀ x ∈ A, ‖x-c‖ ≤ r) :
    μ.real A * Real.exp (-(‖z-∫ x, a•x ∂ProbabilityTheory.cond μ A‖^2+(|a| * r)^2)/2) ≤
      quadraticNormalizer μ a z := by
  let := cond_isProbabilityMeasure hp
  have he := gaussian_scaled_cell_jensen (ProbabilityTheory.cond μ A) a c z hr
    (cond_ae_ball μ A hA c r hball)
  have hm := integral_mono_measure (μ.restrict_le_self (s := A))
    (Filter.Eventually.of_forall (fun x => (quadraticWeight_pos a z x).le))
    (integrable_quadraticWeight μ a z)
  rw [← mass_smul_cond_eq_restrict μ A hp, integral_smul_measure] at hm
  change (μ A).toReal * (∫ x, quadraticWeight a z x ∂ProbabilityTheory.cond μ A) ≤ _ at hm
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans hm
lemma norm_scaled_cell_centered_le (μ : Measure E) [IsProbabilityMeasure μ]
    (A : Set E) (hA : MeasurableSet A) (hp : μ A ≠ 0) (a : ℝ) (c : E) {r : ℝ}
    (hball : ∀ x ∈ A, ‖x-c‖ ≤ r) {x : E} (hx : x ∈ A) :
    ‖a•x-∫ y, a•y ∂ProbabilityTheory.cond μ A‖ ≤ 2*(|a| * r) := by
  let := cond_isProbabilityMeasure hp
  have hm := norm_mean_sub_center_le (ProbabilityTheory.cond μ A) c r
    (cond_ae_ball μ A hA c r hball)
  have hb : ‖x-∫ y, y ∂ProbabilityTheory.cond μ A‖ ≤ 2*r := by
    calc
      _ = ‖(x-c)+(c-∫ y, y ∂ProbabilityTheory.cond μ A)‖ := by congr 1; abel
      _ ≤ ‖x-c‖+‖c-∫ y, y ∂ProbabilityTheory.cond μ A‖ := norm_add_le _ _
      _ ≤ 2*r := by rw [norm_sub_rev c]; linarith [hball x hx]
  rw [integral_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg a)]
end SqrtDiffusion.Channel
