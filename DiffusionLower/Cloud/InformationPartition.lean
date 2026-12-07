import DiffusionLower.Cloud.CondPoincare
import DiffusionLower.External.KLS.Convexity.PrekopaReal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Perspective concavity of the conditioned Gaussian partition

The partition mechanism behind the information-content bound in
`lem:reference-posterior`. All integrability and positivity statements come
from the actual compact ball; Prékopa is the already proved KLS port.
-/

open MeasureTheory Metric Set
open OAI.LeanBlast.KLS
open scoped ENNReal Topology

namespace DiffusionLower.Cloud
noncomputable section

variable {m : ℕ}

def ballPowerPartition (c : Euc m) (σ R β : ℝ) : ℝ :=
  ∫ y in closedBall (0 : Euc m) R, Real.exp (-β * gaussPotential c σ y)

theorem integrableOn_ballPowerWeight (c : Euc m) (σ R β : ℝ) :
    IntegrableOn (fun y => Real.exp (-β * gaussPotential c σ y))
      (closedBall (0 : Euc m) R) :=
  ((contDiff_gaussPotential c σ).continuous.const_mul (-β)).rexp.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

theorem ballPowerPartition_pos {σ R β : ℝ} (_hσ : 0 < σ) (hR : 0 < R)
    (_hβ : 0 < β) (c : Euc m) : 0 < ballPowerPartition c σ R β := by
  rw [ballPowerPartition]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_ballPowerWeight c σ R β)).2 ?_
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le
  · have hsupp : Function.support (fun y : Euc m =>
        Real.exp (-β * gaussPotential c σ y)) = univ := by
      ext y
      simp [Function.mem_support, Real.exp_ne_zero]
    rw [hsupp, univ_inter]
    exact measure_closedBall_pos _ _ hR

theorem convexOn_gaussPotential {σ : ℝ} (hσ : 0 < σ) (c : Euc m) :
    ConvexOn ℝ univ (gaussPotential c σ) := by
  apply convexOn_of_second_fderiv_nonneg
    ((contDiff_gaussPotential c σ).of_le (by norm_num)) convex_univ
  intro y _ v
  rw [secondFDeriv_gaussPotential hσ.ne']
  positivity

/-- The elementary perspective inequality, with its actual normalized weights. -/
theorem convex_perspective_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : E → ℝ} (hV : ConvexOn ℝ univ V) {β γ a b : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (z w : E) :
    (a * β + b * γ) * V ((a * β + b * γ)⁻¹ • (a • z + b • w)) ≤
      a * (β * V (β⁻¹ • z)) + b * (γ * V (γ⁻¹ • w)) := by
  have hδ : 0 < a * β + b * γ := by
    have h : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      linarith
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hβ) (mul_nonneg hb hγ.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hβ.le) (mul_pos h hγ)
  have hsum : a * β / (a * β + b * γ) + b * γ / (a * β + b * γ) = 1 := by
    field_simp
  have hc := hV.2 (mem_univ (β⁻¹ • z)) (mem_univ (γ⁻¹ • w))
    (div_nonneg (mul_nonneg ha hβ.le) hδ.le)
    (div_nonneg (mul_nonneg hb hγ.le) hδ.le) hsum
  have heq : (a * β / (a * β + b * γ)) • (β⁻¹ • z) +
      (b * γ / (a * β + b * γ)) • (γ⁻¹ • w) =
      (a * β + b * γ)⁻¹ • (a • z + b • w) := by
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  rw [heq] at hc
  have hh := mul_le_mul_of_nonneg_left hc hδ.le
  simp only [smul_eq_mul] at hh
  convert hh using 1
  field_simp

private def perspectiveWeight (c : Euc m) (σ R β : ℝ) (z : Euc m) : ℝ :=
  (closedBall (0 : Euc m) (β * R)).indicator
    (fun z => Real.exp (-β * gaussPotential c σ (β⁻¹ • z))) z

private theorem measurable_perspectiveWeight (c : Euc m) (σ R β : ℝ) :
    Measurable (perspectiveWeight c σ R β) := by
  apply Measurable.indicator _ measurableSet_closedBall
  exact (((contDiff_gaussPotential c σ).continuous.comp
    (continuous_const_smul β⁻¹)).const_mul (-β)).rexp.measurable

private theorem integrable_perspectiveWeight (c : Euc m) (σ R β : ℝ) :
    Integrable (perspectiveWeight c σ R β) := by
  change Integrable ((closedBall (0 : Euc m) (β * R)).indicator _)
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact ((((contDiff_gaussPotential c σ).continuous.comp
    (continuous_const_smul β⁻¹)).const_mul (-β)).rexp).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)

private theorem perspectiveWeight_nonneg (c : Euc m) (σ R β : ℝ) (z : Euc m) :
    0 ≤ perspectiveWeight c σ R β z :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

private theorem perspectiveWeight_joint {σ R : ℝ} (hσ : 0 < σ)
    (c : Euc m) {β γ a : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ha : 0 < a) (ha1 : a < 1) (z w : Euc m) :
    perspectiveWeight c σ R β z ^ a * perspectiveWeight c σ R γ w ^ (1 - a) ≤
      perspectiveWeight c σ R (a * β + (1-a) * γ) (a • z + (1-a) • w) := by
  have hb : 0 < 1-a := sub_pos.mpr ha1
  by_cases hz : z ∈ closedBall (0 : Euc m) (β * R)
  · by_cases hw : w ∈ closedBall (0 : Euc m) (γ * R)
    · have hs : a • z + (1-a) • w ∈
          closedBall (0 : Euc m) ((a * β + (1-a) * γ) * R) := by
        simp only [mem_closedBall, dist_zero_right] at hz hw ⊢
        calc
          ‖a • z + (1-a) • w‖ ≤ ‖a • z‖ + ‖(1-a) • w‖ := norm_add_le _ _
          _ = a * ‖z‖ + (1-a) * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos ha, abs_of_pos hb]
          _ ≤ a * (β * R) + (1-a) * (γ * R) :=
            add_le_add (mul_le_mul_of_nonneg_left hz ha.le)
              (mul_le_mul_of_nonneg_left hw hb.le)
          _ = (a * β + (1-a) * γ) * R := by ring
      simp only [perspectiveWeight, indicator_of_mem hz, indicator_of_mem hw,
        indicator_of_mem hs]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.log_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hp := convex_perspective_le (convexOn_gaussPotential hσ c)
        hβ hγ ha.le hb.le (by ring) z w
      nlinarith only [hp]
    · simp only [perspectiveWeight, indicator_of_notMem hw,
        Real.zero_rpow hb.ne', mul_zero]
      exact perspectiveWeight_nonneg _ _ _ _ _
  · simp only [perspectiveWeight, indicator_of_notMem hz,
      Real.zero_rpow ha.ne', zero_mul]
    exact perspectiveWeight_nonneg _ _ _ _ _

private theorem integral_perspectiveWeight {σ R β : ℝ} (hβ : 0 < β)
    (c : Euc m) :
    (∫ z, perspectiveWeight c σ R β z) = β ^ m * ballPowerPartition c σ R β := by
  have heq : perspectiveWeight c σ R β = fun z =>
      (closedBall (0 : Euc m) R).indicator
        (fun y => Real.exp (-β * gaussPotential c σ y)) (β⁻¹ • z) := by
    funext z
    have hmem : β⁻¹ • z ∈ closedBall (0 : Euc m) R ↔
        z ∈ closedBall (0 : Euc m) (β * R) := by
      simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hβ), inv_mul_le_iff₀ hβ]
    by_cases hz : z ∈ closedBall (0 : Euc m) (β * R)
    · simp only [perspectiveWeight, indicator_of_mem hz, indicator_of_mem (hmem.mpr hz)]
    · simp only [perspectiveWeight, indicator_of_notMem hz,
        indicator_of_notMem (mt hmem.mp hz)]
  rw [heq, Measure.integral_comp_inv_smul]
  simp only [Euc, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hβ m), smul_eq_mul]
  rw [integral_indicator measurableSet_closedBall]
  rfl

/-- The dimension-corrected log partition is concave, with no restriction on its center. -/
theorem concaveOn_log_scaled_ballPowerPartition {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    ConcaveOn ℝ (Ioi 0) (fun β => (m : ℝ) * Real.log β +
      Real.log (ballPowerPartition c σ R β)) := by
  have hc := concaveOn_log_integral (convex_Ioi (0 : ℝ))
    (perspectiveWeight c σ R)
    (fun _ _ z => perspectiveWeight_nonneg c σ R _ z)
    (fun β _ => measurable_perspectiveWeight c σ R β)
    (fun β _ => integrable_perspectiveWeight c σ R β)
    (fun β hβ => by
      rw [integral_perspectiveWeight hβ c]
      exact mul_pos (pow_pos hβ m) (ballPowerPartition_pos hσ hR hβ c))
    (fun β hβ γ hγ z w a ha ha1 => by
      simpa only [smul_eq_mul] using perspectiveWeight_joint hσ c hβ hγ ha ha1 z w)
  apply hc.congr
  intro β hβ
  dsimp only
  rw [integral_perspectiveWeight hβ c,
    Real.log_mul (pow_pos hβ m).ne' (ballPowerPartition_pos hσ hR hβ c).ne',
    Real.log_pow]

end
end DiffusionLower.Cloud
