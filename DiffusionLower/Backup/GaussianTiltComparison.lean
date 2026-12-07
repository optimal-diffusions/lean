import DiffusionLower.Backup.GaussianRNSquare
import SqrtDiffusion.Algorithm.V3KLChain

/-!
# Comparison of bounded tilts of two actual Gaussian laws

G3 of the independently reviewed and released Gaussian tilt contract. The
potential discrepancy is measured under the original tilted reference law.
Finite target KL is supplied by the proved analytic RN-square triangle.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Explicit dimension-independent comparison, retaining infinite KL. -/
theorem klDiv_gaussian_bounded_tilts (μ : Measure E) [IsProbabilityMeasure μ]
    (m0 m1 : E) {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B)
    {h0 h1 : E → ℝ} (hh0 : Measurable h0) (hh1 : Measurable h1)
    (hb0 : ∀ x, |h0 x| ≤ B) (hb1 : ∀ x, |h1 x| ≤ B) :
    klDiv μ ((arcGaussian m1 v).tilted h1) ≤
      4*klDiv μ ((arcGaussian m0 v).tilted h0) +
      ENNReal.ofReal (2*Real.exp (2*B)*
        ∫ x, (h1 x-h0 x)^2 ∂(arcGaussian m0 v).tilted h0) +
      ENNReal.ofReal (Real.exp (4*B)*‖m1-m0‖^2/v) := by
  let ν0 := (arcGaussian m0 v).tilted h0
  let νM := (arcGaussian m0 v).tilted h1
  let ν1 := (arcGaussian m1 v).tilted h1
  have hi0 := integrable_exp_of_abs_bounded (arcGaussian m0 v) hh0 hb0
  have hiM := integrable_exp_of_abs_bounded (arcGaussian m0 v) hh1 hb1
  have hi1 := integrable_exp_of_abs_bounded (arcGaussian m1 v) hh1 hb1
  let := isProbabilityMeasure_tilted hi0
  let := isProbabilityMeasure_tilted hiM
  let := isProbabilityMeasure_tilted hi1
  change klDiv μ ν1 ≤ 4*klDiv μ ν0+
    ENNReal.ofReal (2*Real.exp (2*B)*(∫ x, (h1 x-h0 x)^2 ∂ν0))+
    ENNReal.ofReal (Real.exp (4*B)*‖m1-m0‖^2/v)
  by_cases htop : klDiv μ ν0=∞
  · simp [htop]
  have hdiff : ∀ x, |h1 x-h0 x| ≤ 2*B := fun x =>
    (abs_sub (h1 x) (h0 x)).trans (by linarith [hb1 x,hb0 x])
  have htilt : ν0.tilted (h1-h0)=νM := by
    change ((arcGaussian m0 v).tilted h0).tilted (h1-h0)=(arcGaussian m0 v).tilted h1
    rw [tilted_tilted hi0]
    congr 1
    funext x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  let M : ℝ := ∫ x, (h1 x-h0 x)^2 ∂ν0
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  have hpot := klDiv_bounded_tilt_le μ ν0 (hh1.sub hh0) (by positivity : 0 ≤ 2*B) hdiff
  rw [htilt] at hpot
  have hbase : 2*klDiv μ ν0+ENNReal.ofReal (Real.exp (2*B)*M) =
      ENNReal.ofReal (2*(klDiv μ ν0).toReal+Real.exp (2*B)*M) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_toReal htop]
    norm_num
  change klDiv μ νM ≤ 2*klDiv μ ν0+ENNReal.ofReal (Real.exp (2*B)*M) at hpot
  rw [hbase] at hpot
  have hmfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpot
  have hmreal : (klDiv μ νM).toReal ≤
      2*(klDiv μ ν0).toReal+Real.exp (2*B)*M := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpot
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ 2*(klDiv μ ν0).toReal+Real.exp (2*B)*M)] using hh
  obtain ⟨hac0,hac1⟩ := arcGaussian_mutually_ac m0 m1 hv
  have hA : 0 ≤ ‖m0-m1‖^2/v := by positivity
  have hRN := rnSquare_common_tilt_le_exp (arcGaussian m0 v) (arcGaussian m1 v)
    hac0 hac1 hh1 hB hb1 hA (le_of_eq (arcGaussian_rnSquare m0 m1 hv))
  have hfinal := SqrtDiffusion.Algorithm.V3KL.klDiv_le_two_mul_add_of_rnSquare_le μ νM ν1
    (2*(klDiv μ ν0).toReal+Real.exp (2*B)*M)
    (Real.exp (4*B)*(‖m0-m1‖^2/v)) hmfin hmreal hRN.1 hRN.2
  refine hfinal.trans_eq ?_
  have he : 2*(2*(klDiv μ ν0).toReal+Real.exp (2*B)*M)+
      Real.exp (4*B)*(‖m0-m1‖^2/v) =
      4*(klDiv μ ν0).toReal+2*Real.exp (2*B)*M+
        Real.exp (4*B)*‖m1-m0‖^2/v := by rw [norm_sub_rev m0 m1]; ring
  rw [he,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_toReal htop]
  norm_num
  rfl

end DiffusionLower.Backup
