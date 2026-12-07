import SqrtDiffusion.Diffusion.PosteriorGrowthNormalizer

/-! # Uniform linear growth of the actual normalized posterior mean -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-- The source split at four times A bounds the far weighted norm. -/
theorem growth_gaussian_tail (A t r : ℝ) (hA : 1 ≤ A) (ht : 4*A ≤ t)
    (hr0 : 0 ≤ r) (hr : t-A ≤ r) :
    t*Real.exp (-r^2/2) ≤ Real.exp (-A^2/2) := by
  have ht0 : 0 ≤ t := by linarith
  have htA : 0 ≤ t-A := by linarith
  have hs : (t-A)^2 ≤ r^2 := (sq_le_sq₀ htA hr0).2 hr
  have hp := mul_nonneg ht0 (show 0 ≤ t-4*A by linarith)
  have he : t^2/4-r^2/2 ≤ -A^2/2 := by nlinarith
  have hx : t ≤ Real.exp (t^2/4) := by
    nlinarith [Real.add_one_le_exp (t^2/4), sq_nonneg (t-2)]
  calc
    _ ≤ Real.exp (t^2/4)*Real.exp (-r^2/2) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (t^2/4-r^2/2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr he

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Genuine NN prior second moment gives growth uniformly over every u<=U. -/
theorem posteriorMean_linear_growth {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (U : ℝ) {u : ℝ} (hu : u ≤ U) (z : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorMean prior u z‖ ≤ 6*(‖z‖+signalGrowthRadius U D+1) := by
  let A := ‖z‖+signalGrowthRadius U D+1
  let N := Channel.normalizer prior u z
  have hA : 1 ≤ A := by dsimp [A]; linarith [norm_nonneg z, (signalGrowthRadius_pos U hD).le]
  have hN : 0 < N := Channel.normalizer_pos prior u z
  have hden : (1/2 : ℝ)*Real.exp (-A^2/2) ≤ N :=
    normalizer_ge_growthSplit prior hD hm U hu z
  have hw := Channel.integrable_quadraticWeight prior (Real.exp u) z
  have hi : Integrable (fun x : EuclideanSpace ℝ ι =>
      Channel.quadraticWeight (Real.exp u) z x • (Real.exp u • x)) prior := by
    apply Channel.integrable_weighted_polynomial prior (Real.exp u) (Real.exp_pos u) z
      (by fun_prop) (Real.exp u) (Real.exp_pos u).le 1
    intro x
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u), pow_one]
    exact le_rfl
  have hin : Integrable (fun x : EuclideanSpace ℝ ι =>
      Channel.quadraticWeight (Real.exp u) z x * ‖Real.exp u • x‖) prior := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Channel.quadraticWeight_pos _ _ _)] using hi.norm
  have hp (x : EuclideanSpace ℝ ι) :
      Channel.quadraticWeight (Real.exp u) z x * ‖Real.exp u • x‖ ≤
        4*A*Channel.quadraticWeight (Real.exp u) z x + 2*N := by
    have hwpos := (Channel.quadraticWeight_pos (Real.exp u) z x).le
    by_cases hx : ‖Real.exp u • x‖ ≤ 4*A
    · have h := mul_le_mul_of_nonneg_left hx hwpos
      nlinarith
    · have hdist : ‖Real.exp u • x‖-A ≤ ‖z-Real.exp u • x‖ := by
        have ht := norm_sub_le z (z-Real.exp u • x)
        rw [sub_sub_cancel] at ht
        dsimp [A]
        linarith [(signalGrowthRadius_pos U hD).le]
      have ht := growth_gaussian_tail A ‖Real.exp u • x‖ ‖z-Real.exp u • x‖ hA
        (le_of_lt (lt_of_not_ge hx)) (norm_nonneg _) hdist
      change ‖Real.exp u • x‖*Channel.quadraticWeight (Real.exp u) z x ≤ _ at ht
      nlinarith [mul_nonneg (show 0 ≤ 4*A by linarith) hwpos]
  have hnum : (∫ x, Channel.quadraticWeight (Real.exp u) z x * ‖Real.exp u • x‖ ∂prior) ≤
      (4*A+2)*N := by
    calc
      _ ≤ ∫ x, (4*A*Channel.quadraticWeight (Real.exp u) z x + 2*N) ∂prior :=
        integral_mono hin ((hw.const_mul (4*A)).add (integrable_const _)) hp
      _ = (4*A+2)*N := by
        rw [integral_add (hw.const_mul (4*A)) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        change 4*A*N+2*N = _
        ring
  rw [Channel.posteriorMean_eq_integral, Channel.posterior_integral_eq_normalized,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)]
  calc
    _ ≤ N⁻¹ * ∫ x, ‖Channel.quadraticWeight (Real.exp u) z x • (Real.exp u • x)‖ ∂prior :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hN.le)
    _ = N⁻¹ * ∫ x, Channel.quadraticWeight (Real.exp u) z x * ‖Real.exp u • x‖ ∂prior := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Channel.quadraticWeight_pos _ _ _)]
    _ ≤ N⁻¹*((4*A+2)*N) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hN.le)
    _ = 4*A+2 := by field_simp [ne_of_gt hN]
    _ ≤ 6*A := by linarith

end SqrtDiffusion.Diffusion
