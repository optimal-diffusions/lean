import SqrtDiffusion.Channel.MomentDomination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
/-! Coarse all-order averaged posterior centered-moment bounds from exact Gaussian
residual moments and Jensen. These are probability-only integrability bounds,
not intrinsic-dimension exponential estimates. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma norm_integral_pow_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → F} (n : ℕ) (hf : Integrable f ν)
    (hfn : Integrable (fun x => ‖f x‖^n) ν) :
    ‖∫ x, f x ∂ν‖^n ≤ ∫ x, ‖f x‖^n ∂ν := by
  calc
    _ ≤ (∫ x, ‖f x‖ ∂ν)^n :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) n
    _ ≤ _ := (convexOn_pow n).map_integral_le (by fun_prop) isClosed_Ici
      (Filter.Eventually.of_forall (fun x => norm_nonneg (f x))) hf.norm hfn

lemma residual_mean_pow_le_noise_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    ‖z - posteriorMean μ u z‖^n ≤ ∫ x, ‖z - Real.exp u • x‖^n ∂posterior μ u z := by
  have hi := ((memLp_posterior_nat μ u z 2).const_smul (Real.exp u)).integrable (by norm_num)
  change Integrable (fun x : E => Real.exp u • x) (posterior μ u z) at hi
  have hr : Integrable (fun x : E => z - Real.exp u • x) (posterior μ u z) :=
    (integrable_const z).sub hi
  have hp := ((memLp_const z).sub ((memLp_posterior_nat μ u z n).const_smul (Real.exp u))).integrable_norm_pow'
  have h := norm_integral_pow_le (posterior μ u z) n hr hp
  simpa only [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    ← posteriorMean_eq_integral] using h
lemma add_pow_le_coarse (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a+b)^n ≤ 2^n * (a^n+b^n) := by
  rcases le_total a b with h | h
  · calc
      _ ≤ (2*b)^n := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) n
      _ = 2^n*b^n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha n)) (by positivity)
  · calc
      _ ≤ (2*a)^n := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) n
      _ = 2^n*a^n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb n)) (by positivity)

lemma fluctuation_pow_le_residual (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x : E) (n : ℕ) :
    ‖posteriorFluctuation μ u z x‖^n ≤
      2^n * (‖z-posteriorMean μ u z‖^n + ‖z-Real.exp u • x‖^n) := by
  have he : posteriorFluctuation μ u z x =
      (z-posteriorMean μ u z) - (z-Real.exp u • x) := by
    unfold posteriorFluctuation
    abel
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) n).trans
    (add_pow_le_coarse _ _ (norm_nonneg _) (norm_nonneg _) n)

lemma integral_fluctuation_moment_le_noise (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    (∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z) ≤
      2^(n+1) * ∫ x, ‖z-Real.exp u • x‖^n ∂posterior μ u z := by
  have hU := (memLp_posteriorFluctuation μ u z n).integrable_norm_pow'
  have hG := ((memLp_const z).sub ((memLp_posterior_nat μ u z n).const_smul (Real.exp u))).integrable_norm_pow'
  change Integrable (fun x : E => ‖z-Real.exp u • x‖^n) (posterior μ u z) at hG
  have hi := ((integrable_const (‖z-posteriorMean μ u z‖^n)).add hG).const_mul (2^n)
  have h := integral_mono hU hi (fun x => fluctuation_pow_le_residual μ u z x n)
  change (∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z) ≤
    ∫ x, 2^n * (‖z-posteriorMean μ u z‖^n + ‖z-Real.exp u • x‖^n) ∂posterior μ u z at h
  rw [integral_const_mul, integral_add (integrable_const _) hG, integral_const,
    probReal_univ, one_smul] at h
  have hr := residual_mean_pow_le_noise_moment μ u z n
  calc
    _ ≤ _ := h
    _ ≤ _ := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 2^n by positivity)]
lemma measurable_posterior_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) : Measurable (fun p : ℝ × E =>
      ∫ x, ‖posteriorFluctuation μ p.1 p.2 x‖^n ∂posterior μ p.1 p.2) :=
  measurable_posterior_integral μ ((measurable_posteriorFluctuation μ).norm.pow_const n)

lemma integrable_posterior_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    Integrable (fun z => ∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z) (outputLaw μ u) := by
  have hm := (measurable_posterior_fluctuation_moment μ n).comp ((measurable_const (a := u)).prodMk measurable_id)
  apply ((integrable_posterior_noise_moment μ u n).const_mul (2^(n+1))).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  change ‖∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _))]
  exact integral_fluctuation_moment_le_noise μ u z n

lemma integral_fluctuation_moment_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ z, ∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z ∂outputLaw μ u) ≤
      2^(n+1) * ∫ g : E, ‖g‖^n ∂stdGaussian E := by
  rw [← integral_posterior_noise_moment μ u n, ← integral_const_mul]
  exact integral_mono (integrable_posterior_fluctuation_moment μ u n)
    ((integrable_posterior_noise_moment μ u n).const_mul _) (fun z => integral_fluctuation_moment_le_noise μ u z n)
lemma integrable_joint_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    Integrable (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^n) (jointLaw μ u) := by
  have hm : Measurable (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^n) :=
    ((measurable_posteriorFluctuation μ).comp
      (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).norm.pow_const n
  rw [← posterior_disintegration]
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => (memLp_posteriorFluctuation μ u z n).integrable_norm_pow')
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      integrable_posterior_fluctuation_moment μ u n

lemma integrable_fluctuation_moment_power (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n k : ℕ) :
    Integrable (fun z => (∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z)^k) (outputLaw μ u) := by
  have hm := ((measurable_posterior_fluctuation_moment μ n).comp
    ((measurable_const (a := u)).prodMk measurable_id)).pow_const k
  apply (integrable_posterior_fluctuation_moment μ u (n*k)).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  have hi := (memLp_posteriorFluctuation μ u z n).integrable_norm_pow'
  have hik : Integrable (fun x => (‖posteriorFluctuation μ u z x‖^n)^k) (posterior μ u z) := by
    simpa only [← pow_mul] using (memLp_posteriorFluctuation μ u z (n*k)).integrable_norm_pow'
  change ‖(∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z)^k‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (integral_nonneg (fun x => pow_nonneg (norm_nonneg _) _)) _)]
  simpa only [← pow_mul] using (convexOn_pow k).map_integral_le (by fun_prop) isClosed_Ici
    (Filter.Eventually.of_forall (fun x => pow_nonneg (norm_nonneg (posteriorFluctuation μ u z x)) n)) hi hik
end SqrtDiffusion.Channel
