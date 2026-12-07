import SqrtDiffusion.Diffusion.BrownianLevelPath
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Genuine Gaussian moment tails imply uniform summability

The exceptional events are controlled by the actual fourth moment and the
original 2^n seed slots. No independence between these events is needed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

def levelBad (n : ℕ) : Set Seed :=
  ⋃ j : Fin (2^n), {ω : Seed | (4/3:ℝ)^n < |ω (2^n+j.val)|}

theorem measurableSet_levelBad (n : ℕ) : MeasurableSet (levelBad n) := by
  apply MeasurableSet.iUnion
  intro j
  have hm : Measurable (fun ω : Seed => ω (2^n+j.val)) := measurable_pi_apply _
  simpa only [Real.norm_eq_abs] using measurableSet_lt measurable_const hm.norm

theorem levelBad_measure_le (n : ℕ) :
    seedMeasure (levelBad n) ≤ ENNReal.ofReal (fourthMoment*(81/128:ℝ)^n) := by
  have hpos : 0 < (4/3:ℝ)^n := by positivity
  have hid : (2:ℝ)^n*(fourthMoment / (((4/3:ℝ)^n)^4)) =
      fourthMoment*(81/128:ℝ)^n := by
    rw [pow_right_comm]
    calc
      _ = fourthMoment*((2:ℝ)^n/(((4/3:ℝ)^4)^n)) := by ring
      _ = fourthMoment*((2:ℝ)/((4/3:ℝ)^4))^n := by
        congr 1
        exact (div_pow (2:ℝ) ((4/3:ℝ)^4) n).symm
      _ = _ := by norm_num
  calc
    _ ≤ ∑' j : Fin (2^n), seedMeasure {ω : Seed | (4/3:ℝ)^n < |ω (2^n+j.val)|} :=
      measure_iUnion_le _
    _ = ∑ j : Fin (2^n), seedMeasure {ω : Seed | (4/3:ℝ)^n < |ω (2^n+j.val)|} := tsum_fintype _
    _ ≤ ∑ _j : Fin (2^n), ENNReal.ofReal (fourthMoment / (((4/3:ℝ)^n)^4)) :=
      Finset.sum_le_sum (fun _ _ => seed_tail_bound _ hpos)
    _ = ENNReal.ofReal ((2:ℝ)^n*(fourthMoment / (((4/3:ℝ)^n)^4))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        div_nonneg fourthMoment_nonneg (pow_nonneg hpos.le 4))]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat]
    _ = _ := by rw [hid]

theorem levelBad_tsum_ne_top : (∑' n, seedMeasure (levelBad n)) ≠ ∞ := by
  have hs : Summable (fun n : ℕ => fourthMoment*(81/128:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum levelBad_measure_le)

theorem ae_eventually_seed_level_bound :
    ∀ᵐ ω ∂seedMeasure, ∀ᶠ n in atTop,
      ∀ j : Fin (2^n), |ω (2^n+j.val)| ≤ (4/3:ℝ)^n := by
  filter_upwards [ae_eventually_notMem levelBad_tsum_ne_top] with ω hω
  filter_upwards [hω] with n hn
  simpa only [levelBad,mem_iUnion,mem_ofPred_eq,not_exists,not_lt] using hn

def uniformRatio : ℝ := 4/(3*Real.sqrt 2)

theorem uniformRatio_nonneg : 0 ≤ uniformRatio := by unfold uniformRatio; positivity

theorem uniformRatio_lt_one : uniformRatio < 1 := by
  unfold uniformRatio
  apply (div_lt_one (by positivity : (0:ℝ) < 3*Real.sqrt 2)).mpr
  have h : (4/3:ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem amplitude_mul_threshold (n : ℕ) :
    amplitude n * (4/3:ℝ)^n = (1/2)*uniformRatio^n := by
  unfold amplitude uniformRatio
  rw [mul_assoc,← mul_pow]
  congr 2
  ring

theorem ae_eventually_levelPath_norm_bound :
    ∀ᵐ ω ∂seedMeasure, ∀ᶠ n in atTop,
      ‖levelPath n ω‖ ≤ (1/2)*uniformRatio^n := by
  filter_upwards [ae_eventually_seed_level_bound] with ω hω
  filter_upwards [hω] with n hn
  rw [← amplitude_mul_threshold]
  exact levelPath_norm_le n ω (by positivity) hn

theorem ae_summable_norm_levelPath :
    ∀ᵐ ω ∂seedMeasure, Summable (fun n => ‖levelPath n ω‖) := by
  have hs : Summable (fun n : ℕ => (1/2:ℝ)*uniformRatio^n) :=
    (summable_geometric_of_lt_one uniformRatio_nonneg uniformRatio_lt_one).mul_left _
  filter_upwards [ae_eventually_levelPath_norm_bound] with ω hω
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hω] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hn

theorem ae_summable_levelPath :
    ∀ᵐ ω ∂seedMeasure, Summable (fun n => levelPath n ω) := by
  filter_upwards [ae_summable_norm_levelPath] with ω hω
  exact hω.of_norm

end SqrtDiffusion.Diffusion.Brownian
