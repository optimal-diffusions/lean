import SqrtDiffusion.Channel.PosteriorCurveDerivative
import SqrtDiffusion.Channel.NoiseField
import SqrtDiffusion.Channel.CenteredMomentBounds
/-! Centered actual time derivatives of the normalized posterior mean and
fixed-original-datum noise field. The global derivative-under-integral step
for C1 is deliberately not asserted in this module. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorThirdVector (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E :=
  ∫ x, ‖posteriorFluctuation μ u z x‖^2 • posteriorFluctuation μ u z x ∂posterior μ u z
lemma integrable_posteriorThirdVector (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    Integrable (fun x => ‖posteriorFluctuation μ u z x‖^2 • posteriorFluctuation μ u z x) (posterior μ u z) := by
  apply ((memLp_posteriorFluctuation μ u z 3).integrable_norm_pow').mono'
    (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  change ‖‖posteriorFluctuation μ u z x‖^2 • posteriorFluctuation μ u z x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

lemma curve_score_eq_centered (z Y m v : E) :
    inner ℝ (z-Y) (Y-v) = inner ℝ (z-m) (m-v) +
      inner ℝ (Y-m) (z-(2:ℝ)•m+v) - ‖Y-m‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_right]
  rw [real_inner_comm z m, real_inner_comm Y m, real_inner_comm z Y]
  ring

lemma memLp_fluctuation_norm_sq (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    MemLp (fun x => ‖posteriorFluctuation μ u z x‖^2) 2 (posterior μ u z) := by
  apply (memLp_two_iff_integrable_sq (by unfold posteriorFluctuation; fun_prop)).mpr
  simpa only [← pow_mul] using (memLp_posteriorFluctuation μ u z 4).integrable_norm_pow'

lemma memLp_signal_curve_score (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z v : E) :
    MemLp (fun x => inner ℝ (z-Real.exp u•x) (Real.exp u•x-v)) 2 (posterior μ u z) := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have h := ((memLp_const (inner ℝ (z-posteriorMean μ u z) (posteriorMean μ u z-v))).add
    (hU.inner_const (𝕜 := ℝ) (z-(2:ℝ)•posteriorMean μ u z+v))).sub (memLp_fluctuation_norm_sq μ u z)
  convert h using 1
  funext x
  exact curve_score_eq_centered z (Real.exp u • x) (posteriorMean μ u z) v

lemma integral_signal_curve_score_centered (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z v : E) :
    (∫ x, inner ℝ (z-Real.exp u•x) (Real.exp u•x-v) • (Real.exp u•x) ∂posterior μ u z) -
      (∫ x, inner ℝ (z-Real.exp u•x) (Real.exp u•x-v) ∂posterior μ u z) • posteriorMean μ u z =
      posteriorCovariance μ u z (z - (2:ℝ) • posteriorMean μ u z + v) - posteriorThirdVector μ u z := by
  let U := posteriorFluctuation μ u z
  let m := posteriorMean μ u z
  let w := z - (2:ℝ) • m + v
  let c := inner ℝ (z-m) (m-v)
  let ψ := fun x : E => inner ℝ (z-Real.exp u•x) (Real.exp u•x-v)
  have he (x : E) : ψ x = c + inner ℝ (U x) w - ‖U x‖^2 :=
    curve_score_eq_centered z (Real.exp u • x) m v
  have hU2 := memLp_posteriorFluctuation μ u z 2
  change MemLp U 2 (posterior μ u z) at hU2
  have hψ2 : MemLp ψ 2 (posterior μ u z) := memLp_signal_curve_score μ u z v
  have hY2 := (memLp_posterior_nat μ u z 2).const_smul (Real.exp u)
  change MemLp (fun x : E => Real.exp u • x) 2 (posterior μ u z) at hY2
  have hψY : Integrable (fun x => ψ x • (Real.exp u • x)) (posterior μ u z) :=
    (hψ2.smul hY2 : MemLp _ 1 _).integrable (by norm_num)
  have hψm : Integrable (fun x => ψ x • m) (posterior μ u z) :=
    (hψ2.integrable (by norm_num)).smul_const m
  have hcu : Integrable (fun x => c • U x) (posterior μ u z) := (hU2.integrable (by norm_num)).smul c
  have hwu : Integrable (fun x => inner ℝ (U x) w • U x) (posterior μ u z) :=
    integrable_fluctuation_inner_smul_fluctuation μ u z w
  change (∫ x, ψ x • (Real.exp u • x) ∂posterior μ u z) - (∫ x, ψ x ∂posterior μ u z) • m = _
  rw [← integral_smul_const, ← integral_sub hψY hψm]
  have hi : (fun x => ψ x • (Real.exp u • x) - ψ x • m) =
      (fun x => (c • U x + inner ℝ (U x) w • U x) - ‖U x‖^2 • U x) := by
    funext x
    rw [← smul_sub, he]
    change (c + inner ℝ (U x) w - ‖U x‖^2) • U x = _
    module
  have hsum := hcu.add hwu
  change Integrable (fun x => c • U x + inner ℝ (U x) w • U x) (posterior μ u z) at hsum
  have hthird := integrable_posteriorThirdVector μ u z
  change Integrable (fun x => ‖U x‖^2 • U x) (posterior μ u z) at hthird
  rw [hi, integral_sub hsum hthird, integral_add hcu hwu, integral_smul]
  change c • (∫ x, posteriorFluctuation μ u z x ∂posterior μ u z) + _ - _ = _
  rw [integral_posteriorFluctuation, smul_zero, zero_add]
  rw [← posteriorCovariance_apply_eq_integral_fluctuation]
  rfl
lemma hasDerivAt_posteriorMean_along_curve_centered (μ : Measure E) [IsProbabilityMeasure μ]
    {Z : ℝ → E} {u : ℝ} {v : E} (hZ : HasDerivAt Z v u) :
    HasDerivAt (fun t => posteriorMean μ t (Z t))
      (posteriorMean μ u (Z u) + posteriorCovariance μ u (Z u)
        (Z u-(2:ℝ)•posteriorMean μ u (Z u)+v) - posteriorThirdVector μ u (Z u)) u := by
  have h := hasDerivAt_posteriorMean_along_curve_raw μ hZ
  rw [add_sub_assoc, integral_signal_curve_score_centered, ← add_sub_assoc] at h
  exact h

lemma hasDerivAt_posteriorNoiseField_time (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (x g : E) :
    HasDerivAt (fun t => posteriorNoiseField μ t x g)
      (posteriorNoiseField μ u x g - posteriorCovariance μ u (Real.exp u • x+g)
        (g+(2:ℝ)•posteriorNoiseField μ u x g) + posteriorThirdVector μ u (Real.exp u • x+g)) u := by
  have hY := (Real.hasDerivAt_exp u).smul_const x
  have hm := hasDerivAt_posteriorMean_along_curve_centered μ (hY.add_const g)
  have h := hY.sub hm
  convert h using 1
  · rfl
  have he : Real.exp u • x+g-(2:ℝ)•posteriorMean μ u (Real.exp u • x+g)+Real.exp u • x =
      g+(2:ℝ)•posteriorNoiseField μ u x g := by
    unfold posteriorNoiseField
    module
  rw [he]
  unfold posteriorNoiseField
  abel

lemma hasDerivAt_posteriorNoiseField_norm_sq_time (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (x g : E) :
    HasDerivAt (fun t => ‖posteriorNoiseField μ t x g‖^2)
      (2 * inner ℝ (posteriorNoiseField μ u x g)
        (posteriorNoiseField μ u x g - posteriorCovariance μ u (Real.exp u • x+g)
          (g+(2:ℝ)•posteriorNoiseField μ u x g) + posteriorThirdVector μ u (Real.exp u • x+g))) u := by
  exact (hasDerivAt_posteriorNoiseField_time μ u x g).norm_sq
lemma norm_posteriorThirdVector_le_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : ‖posteriorThirdVector μ u z‖ ≤
      ∫ x, ‖posteriorFluctuation μ u z x‖^3 ∂posterior μ u z := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

lemma measurable_posteriorThirdVector (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => posteriorThirdVector μ p.1 p.2) :=
  measurable_posterior_integral μ
    (((measurable_posteriorFluctuation μ).norm.pow_const 2).smul (measurable_posteriorFluctuation μ))

lemma integrable_posteriorThirdVector_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) : Integrable (fun z => ‖posteriorThirdVector μ u z‖^n) (outputLaw μ u) := by
  have hm := ((measurable_posteriorThirdVector μ).comp
    ((measurable_const (a := u)).prodMk measurable_id)).norm.pow_const n
  apply (integrable_fluctuation_moment_power μ u 3 n).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖posteriorThirdVector μ u z‖^n‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorThirdVector_le_moment μ u z) n
end SqrtDiffusion.Channel
