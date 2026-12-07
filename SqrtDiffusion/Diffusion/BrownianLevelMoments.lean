import SqrtDiffusion.Diffusion.BrownianSeries
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Actual fourth moments of the continuous Gaussian-tent levels -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

def pathMomentRatio : ℝ := (1/2:ℝ)^(1/4:ℝ)
def pathMomentScale : ℝ := fourthMoment+1

theorem pathMomentRatio_nonneg : 0≤pathMomentRatio := Real.rpow_nonneg (by norm_num) _
theorem pathMomentRatio_lt_one : pathMomentRatio<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
theorem pathMomentRatio_pow_four : pathMomentRatio^4=(1/2:ℝ) := by
  rw [pathMomentRatio,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
  norm_num

theorem pathMomentScale_nonneg : 0≤pathMomentScale := by dsimp [pathMomentScale]; exact add_nonneg fourthMoment_nonneg (by norm_num)
theorem fourthMoment_le_scale_four : fourthMoment≤pathMomentScale^4 := by
  have h := fourthMoment_nonneg
  dsimp [pathMomentScale]
  nlinarith [show 0≤fourthMoment^2 by positivity,show 0≤fourthMoment^3 by positivity,
    show 0≤fourthMoment^4 by positivity]

/-- The actual finite fourth integral controls the extended fourth seminorm. -/
theorem eLpNorm_four_le_of_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} {f : Ω → V} (hf : MemLp f 4 μ) {R : ℝ} (hR : 0≤R)
    (hb : (∫ ω,‖f ω‖^4 ∂μ)≤R^4) : eLpNorm f 4 μ≤ENNReal.ofReal R := by
  have he : (eLpNorm f 4 μ)^4=ENNReal.ofReal (∫ ω,‖f ω‖^4 ∂μ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4:ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
      (Filter.Eventually.of_forall (fun ω => by positivity))]
    convert h using 1 <;> norm_num [ENNReal.rpow_natCast,ENNReal.ofReal_pow,ofReal_norm]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<4)).mp
  simp only [show (4:ℝ)=(4:ℕ) by norm_num,ENNReal.rpow_natCast]
  rw [he,← ENNReal.ofReal_pow hR]
  exact ENNReal.ofReal_le_ofReal hb

theorem levelPath_norm_four_le (n : ℕ) (ω : Seed) :
    ‖levelPath n ω‖^4≤amplitude n^4*∑ j : Fin (2^n),|ω (2^n+j.val)|^4 := by
  classical
  have hne : (Finset.univ : Finset (Fin (2^n))).Nonempty :=
    ⟨⟨0,pow_pos (by decide : 0<(2:ℕ)) n⟩,Finset.mem_univ _⟩
  let R := Finset.univ.sup' hne (fun j : Fin (2^n) => |ω (2^n+j.val)|)
  obtain ⟨j,hj,hR⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin (2^n) => |ω (2^n+j.val)|)
  have hr : 0≤R := by dsimp [R]; rw [hR]; exact abs_nonneg _
  have hb := levelPath_norm_le n ω hr (fun k => show |ω (2^n+k.val)| ≤ R from Finset.le_sup' (fun j : Fin (2^n) => |ω (2^n+j.val)|) (Finset.mem_univ k))
  calc
    _ ≤ (amplitude n*R)^4 := pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = amplitude n^4*|ω (2^n+j.val)|^4 := by rw [mul_pow]; dsimp [R]; rw [hR]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k : Fin (2^n) => |ω (2^n+k.val)|^4) (fun _ _ => by positivity) hj) (by positivity)

theorem integrable_levelPath_norm_four (n : ℕ) : Integrable (fun ω => ‖levelPath n ω‖^4) seedMeasure := by
  have hi : Integrable (fun ω : Seed => amplitude n^4*∑ j : Fin (2^n),|ω (2^n+j.val)|^4) seedMeasure :=
    (integrable_finsetSum _ (fun j _ => seed_fourthMoment_integrable (2^n+j.val))).const_mul _
  apply hi.mono' (((measurable_levelPath n).norm.pow_const 4).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖levelPath n ω‖^4)]
    exact levelPath_norm_four_le n ω)

theorem memLp_levelPath_four (n : ℕ) : MemLp (levelPath n) 4 seedMeasure := by
  apply (integrable_norm_rpow_iff (p := 4) (measurable_levelPath n).aestronglyMeasurable (by norm_num) (by norm_num)).mp
  convert integrable_levelPath_norm_four n using 1
  norm_num [ENNReal.toReal_ofNat]

theorem integral_levelPath_norm_four_le (n : ℕ) :
    (∫ ω,‖levelPath n ω‖^4 ∂seedMeasure)≤(fourthMoment/16)*(1/2:ℝ)^n := by
  have hi : Integrable (fun ω : Seed => amplitude n^4*∑ j : Fin (2^n),|ω (2^n+j.val)|^4) seedMeasure :=
    (integrable_finsetSum _ (fun j _ => seed_fourthMoment_integrable (2^n+j.val))).const_mul _
  have hb := integral_mono (integrable_levelPath_norm_four n) hi (levelPath_norm_four_le n)
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => seed_fourthMoment_integrable (2^n+j.val))] at hb
  simp only [seed_fourthMoment,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hb
  apply hb.trans_eq
  rw [show amplitude n^4=(amplitude n^2)^2 by ring,amplitude_sq,mul_pow,pow_right_comm]
  have he : (2:ℝ)^n*((1/2:ℝ)^2)^n=(1/2:ℝ)^n := by rw [← mul_pow]; norm_num
  calc
    _ = (fourthMoment/16)*((2:ℝ)^n*((1/2:ℝ)^2)^n) := by ring
    _ = _ := by rw [he]

theorem eLpNorm_levelPath_four_le (n : ℕ) :
    eLpNorm (levelPath n) 4 seedMeasure≤ENNReal.ofReal (pathMomentScale/2*pathMomentRatio^n) := by
  apply eLpNorm_four_le_of_integral (memLp_levelPath_four n) (by positivity [pathMomentScale_nonneg,pathMomentRatio_nonneg])
  apply (integral_levelPath_norm_four_le n).trans
  rw [mul_pow,pow_right_comm,pathMomentRatio_pow_four]
  have hb := mul_le_mul_of_nonneg_right fourthMoment_le_scale_four (pow_nonneg (by norm_num : (0:ℝ)≤1/2) n)
  nlinarith [hb]

theorem rootPath_norm_le (ω : Seed) : ‖rootPath ω‖≤|ω 0| := by
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
  intro t
  rw [rootPath_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.property.2

theorem memLp_rootPath_four : MemLp rootPath 4 seedMeasure := by
  exact (seed_eval_memLp 0 4).mono measurable_rootPath.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using rootPath_norm_le ω))

theorem eLpNorm_rootPath_four_le : eLpNorm rootPath 4 seedMeasure≤ENNReal.ofReal pathMomentScale := by
  apply eLpNorm_four_le_of_integral memLp_rootPath_four pathMomentScale_nonneg
  apply (integral_mono (memLp_rootPath_four.integrable_norm_pow (by norm_num))
    (seed_fourthMoment_integrable 0) (fun ω => pow_le_pow_left₀ (norm_nonneg _) (rootPath_norm_le ω) 4)).trans
  rw [seed_fourthMoment]
  exact fourthMoment_le_scale_four

end SqrtDiffusion.Diffusion.Brownian
