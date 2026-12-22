import SqrtDiffusion.Legacy.Channel.ExponentialMomentBounds
import SqrtDiffusion.Channel.PosteriorCentering
/-! Intrinsic posterior moments for arbitrary real exponents. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma joint_theta_eLpNorm_le (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ q : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (hq : 1 ≤ q) :
    eLpNorm (fun p : E × E => posteriorTheta μ u p.1 p.2) (ENNReal.ofReal q) (jointLaw μ u) ≤
      ENNReal.ofReal (1024*(intrinsicDimension (Fintype.card ι) δ μ.support+q)) := by
  have h := eLpNorm_le_of_exponential (jointLaw μ u) _ (measurable_posteriorTheta_fixed μ u)
    (fun p => posteriorTheta_nonneg μ u p.1 p.2) (C := 32)
    (K := 16*intrinsicDimension (Fintype.card ι) δ μ.support) (q := q) (by norm_num)
    (by linarith [one_le_intrinsicDimension (Fintype.card ι) δ μ.support]) hq
  have he : Integrable (fun p : E × E => Real.exp (posteriorTheta μ u p.1 p.2/32)) (jointLaw μ u) := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using (joint_theta_exp_integrable_and_bound μ u).1
  have hb : (∫ p : E × E, Real.exp (posteriorTheta μ u p.1 p.2/32) ∂jointLaw μ u) ≤
      Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using joint_theta_exp_le_intrinsic μ hδ hu
  exact (h he hb).trans (ENNReal.ofReal_le_ofReal (by linarith))
lemma joint_theta_memLp (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ q : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (hq : 1 ≤ q) :
    MemLp (fun p : E × E => posteriorTheta μ u p.1 p.2) (ENNReal.ofReal q) (jointLaw μ u) :=
  lt_of_le_of_lt (joint_theta_eLpNorm_le μ hδ hu hq) ENNReal.ofReal_lt_top
lemma joint_intrinsic_moment_bounds (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ q : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (hq : 2 ≤ q) :
    MemLp (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^2)
      (ENNReal.ofReal q) (jointLaw μ u) ∧
    MemLp (fun p : E × E => inner ℝ (p.1-posteriorMean μ u p.1)
      (posteriorFluctuation μ u p.1 p.2)) (ENNReal.ofReal q) (jointLaw μ u) ∧
    eLpNorm (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^2)
      (ENNReal.ofReal q) (jointLaw μ u) +
    eLpNorm (fun p : E × E => inner ℝ (p.1-posteriorMean μ u p.1)
      (posteriorFluctuation μ u p.1 p.2)) (ENNReal.ofReal q) (jointLaw μ u) ≤
      ENNReal.ofReal (2048*(intrinsicDimension (Fintype.card ι) δ μ.support+q)) := by
  have hq1 : 1 ≤ q := by linarith
  have hU : Measurable (fun p : E × E => posteriorFluctuation μ u p.1 p.2) := by
    convert (measurable_posteriorFluctuation μ).comp
      (show Measurable (fun p : E × E => ((u,p.1),p.2)) from by fun_prop) using 1
    rfl
  have hm : Measurable (fun p : E × E => posteriorMean μ u p.1) := by
    convert (measurable_posteriorMean μ).comp
      (show Measurable (fun p : E × E => (u,p.1)) from by fun_prop) using 1
    rfl
  have hs : Measurable (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^2) := hU.norm.pow_const 2
  have hr : Measurable (fun p : E × E => inner ℝ (p.1-posteriorMean μ u p.1)
      (posteriorFluctuation μ u p.1 p.2)) := (measurable_fst.sub hm).inner (𝕜 := ℝ) hU
  have hsle : ∀ p : E × E, ‖‖posteriorFluctuation μ u p.1 p.2‖^2‖ ≤
      ‖posteriorTheta μ u p.1 p.2‖ := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (posteriorTheta_nonneg μ u p.1 p.2)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hrle : ∀ p : E × E, ‖inner ℝ (p.1-posteriorMean μ u p.1)
      (posteriorFluctuation μ u p.1 p.2)‖ ≤ ‖posteriorTheta μ u p.1 p.2‖ := by
    intro p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (posteriorTheta_nonneg μ u p.1 p.2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ht := joint_theta_memLp μ hδ hu hq1
  refine ⟨ht.mono hs.aestronglyMeasurable (Filter.Eventually.of_forall hsle),
    ht.mono hr.aestronglyMeasurable (Filter.Eventually.of_forall hrle), ?_⟩
  have hb := joint_theta_eLpNorm_le μ hδ hu hq1
  have hsum := add_le_add ((eLpNorm_mono hs.aestronglyMeasurable hsle).trans hb)
    ((eLpNorm_mono hr.aestronglyMeasurable hrle).trans hb)
  apply hsum.trans_eq
  rw [← ENNReal.ofReal_add (by linarith [one_le_intrinsicDimension (Fintype.card ι) δ μ.support])
    (by linarith [one_le_intrinsicDimension (Fintype.card ι) δ μ.support])]
  congr 1
  ring
end SqrtDiffusion.Channel
