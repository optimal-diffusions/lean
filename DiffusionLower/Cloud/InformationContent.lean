import DiffusionLower.Cloud.InformationPartition
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Information content of the actual ball-conditioned Gaussian

A tangent to the perspective-concave partition proves the centered exponential
moment bound. The center is arbitrary, including centers outside the ball.
-/

open MeasureTheory ProbabilityTheory Metric Set Filter
open OAI.LeanBlast.KLS
open scoped ENNReal Topology

namespace DiffusionLower.Cloud
noncomputable section

variable {m : ℕ}

/-- Every continuous function is bounded almost everywhere on the actual conditioned ball. -/
theorem exists_ae_bound_continuous_ballCond (c : Euc m) (σ R : ℝ)
    {f : Euc m → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, ∀ᵐ y ∂ballCond c σ R, f y ∈ Icc (-B) B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc m) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨B, ?_⟩
  have hae : ∀ᵐ y ∂ballCond c σ R, y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  filter_upwards [hae] with y hy
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB y hy)

theorem integrable_exp_mul_continuous_ballCond {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ} (hf : Continuous f) (θ : ℝ) :
    Integrable (fun y => Real.exp (θ * f y)) (ballCond c σ R) := by
  let := isProbabilityMeasure_ballCond hσ hR c
  obtain ⟨B, hB⟩ := exists_ae_bound_continuous_ballCond c σ R hf
  exact integrable_exp_mul_of_mem_Icc hf.measurable.aemeasurable hB

theorem integrableExpSet_continuous_ballCond {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ} (hf : Continuous f) :
    integrableExpSet f (ballCond c σ R) = univ := by
  ext θ
  simp only [mem_univ, iff_true]
  exact integrable_exp_mul_continuous_ballCond hσ hR c hf θ

/-- The power partition is the actual posterior exponential moment, with its normalizer. -/
theorem mgf_gaussPotential_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (c : Euc m) (θ : ℝ) :
    mgf (gaussPotential c σ) (ballCond c σ R) θ =
      ballPowerPartition c σ R (1 - θ) / ballPowerPartition c σ R 1 := by
  rw [mgf, integral_ballCond hσ hR]
  have hd : ballPowerPartition c σ R 1 = ballWeight c σ R := by
    simp only [ballPowerPartition, ballWeight, neg_mul, one_mul]
  rw [hd]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring

theorem hasDerivAt_log_scaled_ballPowerPartition_one {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    HasDerivAt (fun β => (m : ℝ) * Real.log β +
      Real.log (ballPowerPartition c σ R β))
      ((m : ℝ) - ∫ y, gaussPotential c σ y ∂ballCond c σ R) 1 := by
  let := isProbabilityMeasure_ballCond hσ hR c
  have hZ : 0 < ballPowerPartition c σ R 1 :=
    ballPowerPartition_pos hσ hR (by norm_num) c
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (gaussPotential c σ)
      (ballCond c σ R)) := by
    rw [integrableExpSet_continuous_ballCond hσ hR c
      (contDiff_gaussPotential c σ).continuous, interior_univ]
    exact mem_univ _
  have hm : HasDerivAt (mgf (gaussPotential c σ) (ballCond c σ R))
      (∫ y, gaussPotential c σ y ∂ballCond c σ R) 0 := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using (hasDerivAt_mgf h0)
  have hp : HasDerivAt (ballPowerPartition c σ R)
      (-(ballPowerPartition c σ R 1) * ∫ y, gaussPotential c σ y ∂ballCond c σ R) 1 := by
    have hd : HasDerivAt (fun β : ℝ => 1 - β) (-1) 1 := by
      convert (hasDerivAt_const (1 : ℝ) 1).fun_sub (hasDerivAt_id (1 : ℝ)) using 1 <;> norm_num
    have hm' : HasDerivAt (mgf (gaussPotential c σ) (ballCond c σ R))
        (∫ y, gaussPotential c σ y ∂ballCond c σ R) ((fun β : ℝ => 1 - β) 1) := by
      simpa only [sub_self] using hm
    have hh := (hm'.comp (1 : ℝ) hd).const_mul (ballPowerPartition c σ R 1)
    convert hh using 1
    · funext β
      dsimp only [Function.comp_apply]
      rw [mgf_gaussPotential_ballCond hσ hR]
      simp only [sub_sub_cancel]
      field_simp
    · ring
  have hh := ((Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).const_mul (m : ℝ)).add
    (hp.log hZ.ne')
  convert hh using 1
  simp only [inv_one, mul_one]
  field_simp
  ring

theorem log_mgf_gaussPotential_ballCond {σ R θ : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hθ : θ < 1) (c : Euc m) :
    Real.log (∫ y, Real.exp (θ * (gaussPotential c σ y -
      ∫ z, gaussPotential c σ z ∂ballCond c σ R)) ∂ballCond c σ R) ≤
      (m : ℝ) * (-Real.log (1 - θ) - θ) := by
  let := isProbabilityMeasure_ballCond hσ hR c
  let L : ℝ → ℝ := fun β => (m : ℝ) * Real.log β +
    Real.log (ballPowerPartition c σ R β)
  let e : ℝ := ∫ z, gaussPotential c σ z ∂ballCond c σ R
  have hβ : 0 < 1 - θ := sub_pos.mpr hθ
  have hc : ConcaveOn ℝ (Ioi 0) L := concaveOn_log_scaled_ballPowerPartition hσ hR c
  have hd : HasDerivAt L ((m : ℝ) - e) 1 :=
    hasDerivAt_log_scaled_ballPowerPartition_one hσ hR c
  have ht : L (1 - θ) ≤ L 1 + ((m : ℝ) - e) * ((1 - θ) - 1) := by
    rcases lt_trichotomy (1 - θ) 1 with hh | hh | hh
    · have hs := hc.le_slope_of_hasDerivAt hβ (by norm_num) hh hd
      rw [slope_def_field] at hs
      have hp := (le_div_iff₀ (sub_pos.mpr hh)).mp hs
      nlinarith
    · rw [hh]
      simp
    · have hs := hc.slope_le_of_hasDerivAt (by norm_num) hβ hh hd
      rw [slope_def_field] at hs
      have hp := (div_le_iff₀ (sub_pos.mpr hh)).mp hs
      linarith
  have hZ : 0 < ballPowerPartition c σ R 1 :=
    ballPowerPartition_pos hσ hR (by norm_num) c
  have hZβ : 0 < ballPowerPartition c σ R (1 - θ) :=
    ballPowerPartition_pos hσ hR hβ c
  have heq : (∫ y, Real.exp (θ * (gaussPotential c σ y - e)) ∂ballCond c σ R) =
      Real.exp (-θ * e) *
        (ballPowerPartition c σ R (1 - θ) / ballPowerPartition c σ R 1) := by
    rw [← mgf_gaussPotential_ballCond hσ hR c θ, mgf, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
  change Real.log (∫ y, Real.exp (θ * (gaussPotential c σ y - e)) ∂ballCond c σ R) ≤ _
  rw [heq, Real.log_mul (Real.exp_pos _).ne' (div_pos hZβ hZ).ne', Real.log_exp,
    Real.log_div hZβ.ne' hZ.ne']
  dsimp [L] at ht
  rw [Real.log_one, mul_zero, zero_add] at ht
  nlinarith only [ht]

end
end DiffusionLower.Cloud
