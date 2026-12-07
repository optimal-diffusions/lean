import SqrtDiffusion.Channel.Moments
import SqrtDiffusion.Channel.GaussianPolynomialBound
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma exists_bound_norm_pow_quadraticWeight (a : ℝ) (ha : 0 < a) (z : E) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ^ n * quadraticWeight a z x ≤ C := by
  obtain ⟨D, hD, hDb⟩ := polynomial_gaussian_bound (show (0:ℝ) < 1/2 by norm_num) n
  let B := (‖z‖+1)/a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B ^ n * D, mul_nonneg (pow_nonneg hB _) hD, fun x => ?_⟩
  have hn : ‖x‖ ≤ B * (1+‖z-a•x‖) := by
    have h := norm_sub_le z (z-a•x)
    simp only [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
    have hx : a * ‖x‖ ≤ (‖z‖+1) * (1+‖z-a•x‖) := by
      nlinarith [norm_nonneg z, norm_nonneg (z-a•x)]
    dsimp [B]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hx)
  calc
    ‖x‖ ^ n * quadraticWeight a z x ≤ (B * (1+‖z-a•x‖)) ^ n * quadraticWeight a z x := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (quadraticWeight_pos a z x).le
    _ = B ^ n * ((1+‖z-a•x‖)^n * Real.exp (-(1/2)*‖z-a•x‖^2)) := by
      rw [mul_pow]
      unfold quadraticWeight
      rw [show -‖z-a•x‖^2/2 = -(1/2)*‖z-a•x‖^2 by ring]
      ring
    _ ≤ B ^ n * D := mul_le_mul_of_nonneg_left (hDb _ (norm_nonneg _)) (pow_nonneg hB _)

lemma integrable_norm_pow_posterior (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ n) (posterior μ u z) := by
  change Integrable (fun x : E => ‖x‖ ^ n)
    (μ.tilted (fun x => -‖z-Real.exp u•x‖^2/2))
  rw [integrable_tilted_iff (integrable_quadraticWeight μ (Real.exp u) z)]
  obtain ⟨C, hC, hbound⟩ := exists_bound_norm_pow_quadraticWeight (Real.exp u) (Real.exp_pos _) z n
  apply (integrable_const C).mono' (by fun_prop)
  filter_upwards [] with x
  simpa only [quadraticWeight, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (norm_nonneg x) n), mul_comm] using hbound x

lemma memLp_posterior_nat (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) : MemLp id n (posterior μ u z) := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using (memLp_zero_iff_aestronglyMeasurable (f := (id : E → E)) (μ := posterior μ u z)).mpr aestronglyMeasurable_id
  rw [← integrable_norm_rpow_iff (f := (id : E → E)) (μ := posterior μ u z) aestronglyMeasurable_id (by exact_mod_cast hn) (by simp)]
  simpa using integrable_norm_pow_posterior μ u z n

lemma memLp_signalPosterior_nat (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) : MemLp id n (signalPosterior μ u z) := by
  rw [signalPosterior, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_posterior_nat μ u z n).const_smul (Real.exp u)

end SqrtDiffusion.Channel
