import DiffusionLower.Cloud.DifferentiableApproximation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Genuine density comparisons on the conditioning ball

The Gaussian density is bounded above globally and bounded below on the
compact conditioning ball. These comparisons transfer finite energy to
ordinary volume without any derivative bound.
-/

open MeasureTheory Metric InnerProductSpace
open OAI.LeanBlast.KLS
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

private theorem gaussPotential_nonneg (c : Euc m) (σ : ℝ) (y : Euc m) :
    0 ≤ gaussPotential c σ y := by
  unfold gaussPotential
  positivity

private theorem gaussPotential_le_ball {σ R : ℝ} (hσ : 0 < σ) (_hR : 0 < R)
    (c : Euc m) {y : Euc m} (hy : y ∈ closedBall (0 : Euc m) R) :
    gaussPotential c σ y ≤ (2 * σ ^ 2)⁻¹ * (R + ‖c‖) ^ 2 := by
  have hyR : ‖y‖ ≤ R := by simpa using hy
  have hnorm : ‖y - c‖ ≤ R + ‖c‖ :=
    (norm_sub_le y c).trans (add_le_add hyR le_rfl)
  unfold gaussPotential
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)

private theorem potentialMeasure_gauss_le {σ : ℝ} (hσ : 0 < σ) (c : Euc m) :
    potentialMeasure (gaussPotential c σ) ≤
      ENNReal.ofReal ((potentialPartition (gaussPotential c σ))⁻¹) • volume := by
  rw [potentialMeasure_eq_densityMeasure, densityMeasure]
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards with y
  apply ENNReal.ofReal_le_ofReal
  unfold potentialDensity
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left
    (inv_nonneg.mpr (potentialPartition_pos (integrable_exp_neg_gaussPotential hσ c)).le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gaussPotential_nonneg c σ y)))

/-- The actual conditioned Gaussian has a globally bounded volume density. -/
theorem ballCond_le_volume {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ballCond c σ R ≤ C • volume := by
  let P := potentialMeasure (gaussPotential c σ)
  have hprob := isProbabilityMeasure_potentialMeasure (integrable_exp_neg_gaussPotential hσ c)
  let := hprob
  let a := (P (closedBall (0 : Euc m) R))⁻¹
  let b := ENNReal.ofReal ((potentialPartition (gaussPotential c σ))⁻¹)
  refine ⟨a * b, ENNReal.mul_ne_top ?_ ?_, ?_⟩
  · exact ENNReal.inv_ne_top.mpr (measure_ball_ne_zero hσ hR c)
  · exact ENNReal.ofReal_ne_top
  · rw [ballCond_eq, ← smul_smul]
    exact smul_le_smul_left _ ((Measure.restrict_le_self).trans (potentialMeasure_gauss_le hσ c))

/-- On the original ball, volume is dominated by the actual posterior measure.
This proves ordinary finite-energy integrability locally. -/
theorem volume_ball_le_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ volume.restrict (closedBall (0 : Euc m) R) ≤
      C • ballCond c σ R := by
  let P := potentialMeasure (gaussPotential c σ)
  let B := closedBall (0 : Euc m) R
  let q : ℝ := Real.exp (-((2 * σ ^ 2)⁻¹ * (R + ‖c‖) ^ 2)) /
    potentialPartition (gaussPotential c σ)
  have hZ := potentialPartition_pos (integrable_exp_neg_gaussPotential hσ c)
  have hq : 0 < q := div_pos (Real.exp_pos _) hZ
  have hlow : ENNReal.ofReal q • volume.restrict B ≤ P.restrict B := by
    change ENNReal.ofReal q • volume.restrict B ≤
      (densityMeasure (potentialDensity (gaussPotential c σ))).restrict B
    rw [densityMeasure, restrict_withDensity measurableSet_closedBall, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    apply ENNReal.ofReal_le_ofReal
    unfold potentialDensity
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (gaussPotential_le_ball hσ hR c hy))) hZ.le
  have hprob := isProbabilityMeasure_potentialMeasure (integrable_exp_neg_gaussPotential hσ c)
  let := hprob
  have hres : P.restrict B ≤ ballCond c σ R := by
    rw [ballCond_eq]
    have hmass : P B ≤ 1 := prob_le_one
    have hone : (1 : ℝ≥0∞) ≤ (P B)⁻¹ :=
      ENNReal.one_le_inv.mpr hmass
    calc
      P.restrict B = (1 : ℝ≥0∞) • P.restrict B := by simp
      _ ≤ (P B)⁻¹ • P.restrict B := by gcongr
  refine ⟨(ENNReal.ofReal q)⁻¹, ENNReal.inv_ne_top.mpr ((ne_of_gt ∘ ENNReal.ofReal_pos.mpr) hq), ?_⟩
  have h := smul_le_smul_left ((ENNReal.ofReal q)⁻¹) (hlow.trans hres)
  simpa only [smul_smul, ENNReal.inv_mul_cancel ((ne_of_gt ∘ ENNReal.ofReal_pos.mpr) hq)
    ENNReal.ofReal_ne_top, one_smul] using h

/-- Continuity alone gives genuine square integrability on this compact support. -/
theorem memLp_continuous_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (c : Euc m) {f : Euc m → ℝ} (hf : Continuous f) :
    MemLp f 2 (ballCond c σ R) := by
  let := isProbabilityMeasure_ballCond hσ hR c
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc m) R).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.measurable.aestronglyMeasurable C
  filter_upwards [ProbabilityTheory.ae_cond_mem measurableSet_closedBall] with y hy
  exact hC y hy

end
end DiffusionLower.Cloud
