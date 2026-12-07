import SqrtDiffusion.Diffusion.BrownianUniformTail
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # The actual measurable, uniformly convergent continuous-path series

This constructs a probability measure on the canonical Borel path space.
Its full Brownian finite-dimensional law is a subsequent theorem obligation.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

def partialPath (m : ℕ) (ω : Seed) : UnitPath :=
  rootPath ω + ∑ n ∈ Finset.range m, levelPath n ω

/-- The total `tsum` convention is explicit; laws below use proved a.e. summability. -/
def seriesPath (ω : Seed) : UnitPath := rootPath ω + ∑' n, levelPath n ω

theorem measurable_seriesPath : Measurable seriesPath :=
  measurable_rootPath.add (Measurable.tsum measurable_levelPath)

theorem measurable_partialPath (m : ℕ) : Measurable (partialPath m) := by
  unfold partialPath
  exact measurable_rootPath.add (Finset.measurable_sum _ (fun n _ => measurable_levelPath n))

theorem seriesPath_of_not_summable (ω : Seed) (h : ¬ Summable (fun n => levelPath n ω)) :
    seriesPath ω = rootPath ω := by
  simp only [seriesPath,tsum_eq_zero_of_not_summable h,add_zero]

theorem tendsto_partialPath (ω : Seed) (h : Summable (fun n => levelPath n ω)) :
    Tendsto (fun m => partialPath m ω) atTop (𝓝 (seriesPath ω)) :=
  tendsto_const_nhds.add h.hasSum.tendsto_sum_nat

theorem ae_tendsto_partialPath :
    ∀ᵐ ω ∂seedMeasure, Tendsto (fun m => partialPath m ω) atTop (𝓝 (seriesPath ω)) := by
  filter_upwards [ae_summable_levelPath] with ω hω
  exact tendsto_partialPath ω hω

theorem ae_tendsto_supNorm_error :
    ∀ᵐ ω ∂seedMeasure, Tendsto (fun m => ‖partialPath m ω-seriesPath ω‖) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_partialPath] with ω hω
  have hc : Tendsto (fun _ : ℕ => seriesPath ω) atTop (𝓝 (seriesPath ω)) := tendsto_const_nhds
  simpa only [sub_self,norm_zero] using (hω.sub hc).norm

theorem seriesPath_apply (ω : Seed) (h : Summable (fun n => levelPath n ω))
    (t : Icc (0:ℝ) 1) :
    seriesPath ω t = (t:ℝ)*ω 0 + ∑' n, levelPath n ω t := by
  change rootPath ω t + (∑' n, levelPath n ω) t = _
  rw [rootPath_apply]
  congr 1
  exact (ContinuousMap.evalCLM ℝ t).map_tsum h

theorem seriesPath_left_of_summable (ω : Seed) (h : Summable (fun n => levelPath n ω)) :
    seriesPath ω ⟨0,by norm_num⟩ = 0 := by
  rw [seriesPath_apply ω h]
  simp only [levelPath_left,tsum_zero,zero_mul,add_zero]

theorem seriesPath_right_of_summable (ω : Seed) (h : Summable (fun n => levelPath n ω)) :
    seriesPath ω ⟨1,by norm_num⟩ = ω 0 := by
  rw [seriesPath_apply ω h]
  simp only [levelPath_right,tsum_zero,one_mul,add_zero]

/-- Actual pushforward law; full finite-dimensional identification is proved separately. -/
def unitPathLaw : Measure UnitPath := seedMeasure.map seriesPath

instance : IsProbabilityMeasure unitPathLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_seriesPath.aemeasurable).mpr inferInstance

theorem unitPathLaw_initial : ∀ᵐ w ∂unitPathLaw, w ⟨0,by norm_num⟩ = 0 := by
  have hset : MeasurableSet {w : UnitPath | w ⟨0,by norm_num⟩ = 0} := by
    exact (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
  apply (ae_map_iff measurable_seriesPath.aemeasurable hset).mpr
  filter_upwards [ae_summable_levelPath] with ω hω
  exact seriesPath_left_of_summable ω hω

theorem unitPathLaw_terminal :
    unitPathLaw.map (fun w => w ⟨1,by norm_num⟩) = gaussianReal 0 1 := by
  rw [unitPathLaw,Measure.map_map (ContinuousMap.measurable_eval _) measurable_seriesPath]
  calc
    _ = seedMeasure.map (fun ω => ω 0) := by
      apply Measure.map_congr
      filter_upwards [ae_summable_levelPath] with ω hω
      exact seriesPath_right_of_summable ω hω
    _ = _ := seed_eval_map 0

end SqrtDiffusion.Diffusion.Brownian
