import DiffusionLower.Model.Basic
import SqrtDiffusion.Channel.GaussianDensity
import Mathlib.Probability.ConditionalProbability

/-!
# Revised conditioned cloud: exact common ball and recognition events

This module contains the literal geometry of (2.5) and (2.13), before and
after dilation by sqrt(delta). Dimension and the word-index type are distinct.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised
noncomputable section

/-- The actual public ball of Construction 2.3 in working dimension d. -/
def publicBall (d : ℕ) : Set (Euc d) :=
  Metric.closedBall 0 (Real.sqrt d)

theorem measurableSet_publicBall (d : ℕ) : MeasurableSet (publicBall d) :=
  measurableSet_closedBall

theorem gaussian_publicBall_ne_zero {d : ℕ} (hd : 0 < d) :
    stdGaussian (Euc d) (publicBall d) ≠ 0 := by
  refine ne_of_gt ?_
  rw [SqrtDiffusion.Channel.stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_publicBall d)]
  let f (x : Euc d) : ℝ≥0∞ :=
    ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card (Fin d) * Real.exp (-‖x‖^2/2))
  change 0 < ∫⁻ x in publicBall d, f x
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hsup : Function.support f = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    change f x ≠ 0
    have hpos : 0 < ((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card (Fin d)
        * Real.exp (-‖x‖^2/2) := by positivity
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [setLIntegral_pos_iff hf, hsup, Set.univ_inter]
  exact measure_closedBall_pos _ _ (Real.sqrt_pos.2 (by exact_mod_cast hd))

/-- Standard Gaussian conditioned on the actual revised public ball. -/
def reference (d : ℕ) : Measure (Euc d) :=
  (stdGaussian (Euc d))[|publicBall d]

theorem isProbabilityMeasure_reference {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (reference d) :=
  cond_isProbabilityMeasure (gaussian_publicBall_ne_zero hd)

theorem reference_apply (d : ℕ) (s : Set (Euc d)) :
    reference d s = (stdGaussian (Euc d) (publicBall d))⁻¹ *
      stdGaussian (Euc d) (publicBall d ∩ s) :=
  cond_apply (measurableSet_publicBall d) _ s

theorem reference_publicBall_compl (d : ℕ) : reference d (publicBall d)ᶜ = 0 := by
  rw [reference_apply]
  simp

/-- The noised observation is decoded through its half-coordinate. -/
def rawRecognition {d : ℕ} {ι : Type*} (Y : ι → Euc d) : Set (Euc d) :=
  {x | ∃ i, ‖(1/2 : ℝ) • x-Y i‖^2 ≤ 3*(d : ℝ)/4}

def dilate {d : ℕ} (δ : ℝ) (x : Euc d) : Euc d := Real.sqrt δ • x

def undilate {d : ℕ} (δ : ℝ) (x : Euc d) : Euc d := (Real.sqrt δ)⁻¹ • x

theorem undilate_dilate {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Euc d) :
    undilate δ (dilate δ x) = x := by
  simp [undilate, dilate, smul_smul, (Real.sqrt_pos.2 hδ).ne']

theorem dilate_undilate {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Euc d) :
    dilate δ (undilate δ x) = x := by
  simp [undilate, dilate, smul_smul, (Real.sqrt_pos.2 hδ).ne']

/-- The post-dilation recognition event used with the actual terminal law. -/
def recognition {d : ℕ} {ι : Type*} (δ : ℝ) (Y : ι → Euc d) : Set (Euc d) :=
  undilate δ ⁻¹' rawRecognition Y

theorem recognition_eq_dilate_image {d : ℕ} {ι : Type*} {δ : ℝ}
    (hδ : 0 < δ) (Y : ι → Euc d) :
    recognition δ Y = dilate δ '' rawRecognition Y := by
  ext x
  constructor
  · intro hx
    exact ⟨undilate δ x, hx, dilate_undilate hδ x⟩
  · rintro ⟨y, hy, rfl⟩
    change undilate δ (dilate δ y) ∈ rawRecognition Y
    rwa [undilate_dilate hδ]

theorem measurableSet_rawRecognition {d : ℕ} {ι : Type*} [Countable ι]
    (Y : ι → Euc d) : MeasurableSet (rawRecognition Y) := by
  classical
  have h : rawRecognition Y = ⋃ i, {x : Euc d | ‖(1/2 : ℝ) • x-Y i‖^2 ≤ 3*(d : ℝ)/4} := by
    ext x
    simp [rawRecognition]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_recognition {d : ℕ} {ι : Type*} [Countable ι]
    (δ : ℝ) (Y : ι → Euc d) : MeasurableSet (recognition δ Y) :=
  (measurableSet_rawRecognition Y).preimage (by unfold undilate; fun_prop)

set_option maxHeartbeats 800000 in
theorem measurableSet_joint_recognition {d : ℕ} {ι : Type*} [Countable ι]
    (δ : ℝ) :
    MeasurableSet {p : (ι → Euc d) × Euc d | p.2 ∈ recognition δ p.1} := by
  classical
  have h : {p : (ι → Euc d) × Euc d | p.2 ∈ recognition δ p.1} =
      ⋃ i, {p : (ι → Euc d) × Euc d |
        ‖(1/2 : ℝ) • (undilate δ p.2)-p.1 i‖^2 ≤ 3*(d : ℝ)/4} := by
    ext p
    simp [recognition, rawRecognition]
  rw [h]
  apply MeasurableSet.iUnion
  intro i
  have h₁ : Measurable (fun p : (ι → Euc d) × Euc d => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (undilate δ : Euc d → Euc d) := by unfold undilate; fun_prop
  have hp : Measurable (Prod.snd : ((ι → Euc d) × Euc d) → Euc d) := measurable_snd
  have h₃ := h₂.comp hp
  have h₄ : Measurable (fun p : (ι → Euc d) × Euc d => (1/2 : ℝ) • (undilate δ p.2)) :=
    (measurable_const (a := (1/2 : ℝ))).smul h₃
  have hm := ((h₄.sub h₁).norm.pow_const 2)
  exact measurableSet_le hm measurable_const

end
end DiffusionLower.Cloud.Revised
