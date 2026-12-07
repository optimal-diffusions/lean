import SqrtDiffusion.Diffusion.BrownianLevelMoments

/-! # Genuine fourth moments of the uniformly constructed Brownian path

Finite Minkowski bounds and Fatou apply to the existing almost-everywhere
uniform limit. No integrability property of that limit is an input.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

def unitPathMomentBound : ℝ := pathMomentScale + pathMomentScale/2/(1-pathMomentRatio)

theorem unitPathMomentBound_nonneg : 0≤unitPathMomentBound := by
  dsimp [unitPathMomentBound]
  exact add_nonneg pathMomentScale_nonneg (div_nonneg (div_nonneg pathMomentScale_nonneg (by norm_num)) (sub_nonneg.mpr pathMomentRatio_lt_one.le))

theorem sum_pathMomentRatio_le (m : ℕ) :
    (∑ n ∈ Finset.range m,pathMomentRatio^n)≤(1-pathMomentRatio)⁻¹ := by
  rw [← tsum_geometric_of_lt_one pathMomentRatio_nonneg pathMomentRatio_lt_one]
  exact (hasSum_geometric_of_lt_one pathMomentRatio_nonneg pathMomentRatio_lt_one).summable.sum_le_tsum
    _ (fun _ _ => pow_nonneg pathMomentRatio_nonneg _)

set_option maxHeartbeats 800000 in
theorem eLpNorm_partialPath_four_le (m : ℕ) :
    eLpNorm (partialPath m) 4 seedMeasure≤ENNReal.ofReal unitPathMomentBound := by
  have he : partialPath m = rootPath + ∑ n ∈ Finset.range m,levelPath n := by
    funext ω; simp [partialPath]
  rw [he]
  calc
    _ ≤ eLpNorm rootPath 4 seedMeasure + eLpNorm (∑ n ∈ Finset.range m,levelPath n) 4 seedMeasure := eLpNorm_add_le (f := rootPath) (g := ∑ n ∈ Finset.range m,levelPath n) (p := 4) (μ := seedMeasure) (by norm_num)
    _ ≤ ENNReal.ofReal pathMomentScale + ∑ n ∈ Finset.range m,ENNReal.ofReal (pathMomentScale/2*pathMomentRatio^n) :=
      add_le_add eLpNorm_rootPath_four_le ((eLpNorm_sum_le (f := levelPath) (s := Finset.range m) (p := 4) (μ := seedMeasure) (by norm_num)).trans (Finset.sum_le_sum (fun n _ => eLpNorm_levelPath_four_le n)))
    _ = ENNReal.ofReal (pathMomentScale+pathMomentScale/2*∑ n ∈ Finset.range m,pathMomentRatio^n) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity [pathMomentScale_nonneg,pathMomentRatio_nonneg]),← ENNReal.ofReal_add pathMomentScale_nonneg (by positivity [pathMomentScale_nonneg,pathMomentRatio_nonneg])]
      congr 1; rw [Finset.mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      dsimp [unitPathMomentBound]
      simpa only [div_eq_mul_inv] using add_le_add_right (mul_le_mul_of_nonneg_left (sum_pathMomentRatio_le m) (div_nonneg pathMomentScale_nonneg (by norm_num : (0:ℝ)≤2))) pathMomentScale)

theorem eLpNorm_seriesPath_four_le :
    eLpNorm seriesPath 4 seedMeasure≤ENNReal.ofReal unitPathMomentBound :=
  Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall eLpNorm_partialPath_four_le)
    (fun m => (measurable_partialPath m).aestronglyMeasurable)
    measurable_seriesPath.aestronglyMeasurable ae_tendsto_partialPath

theorem memLp_seriesPath_four : MemLp seriesPath 4 seedMeasure :=
  eLpNorm_seriesPath_four_le.trans_lt ENNReal.ofReal_lt_top

theorem memLp_unitPath_four : MemLp (id : UnitPath → UnitPath) 4 unitPathLaw := by
  rw [unitPathLaw]
  exact (memLp_map_measure_iff (by fun_prop) measurable_seriesPath.aemeasurable).mpr memLp_seriesPath_four

theorem eLpNorm_unitPath_four_le :
    eLpNorm (id : UnitPath → UnitPath) 4 unitPathLaw≤ENNReal.ofReal unitPathMomentBound := by
  rw [unitPathLaw,eLpNorm_map_measure (by fun_prop) measurable_seriesPath.aemeasurable]
  exact eLpNorm_seriesPath_four_le

theorem integral_four_le_of_eLpNorm {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} {f : Ω → V} (hf : MemLp f 4 μ) {R : ℝ} (hR : 0≤R)
    (hb : eLpNorm f 4 μ≤ENNReal.ofReal R) : (∫ ω,‖f ω‖^4 ∂μ)≤R^4 := by
  have he : (eLpNorm f 4 μ)^4=ENNReal.ofReal (∫ ω,‖f ω‖^4 ∂μ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4:ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
      (Filter.Eventually.of_forall (fun ω => by positivity))]
    convert h using 1 <;> norm_num [ENNReal.rpow_natCast,ENNReal.ofReal_pow,ofReal_norm]
  have h := pow_le_pow_left' hb 4
  rw [he,← ENNReal.ofReal_pow hR] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem integral_unitPath_norm_four_le :
    (∫ w : UnitPath,‖w‖^4 ∂unitPathLaw)≤unitPathMomentBound^4 :=
  integral_four_le_of_eLpNorm memLp_unitPath_four unitPathMomentBound_nonneg eLpNorm_unitPath_four_le

end SqrtDiffusion.Diffusion.Brownian
