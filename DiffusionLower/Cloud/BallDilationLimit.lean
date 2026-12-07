import DiffusionLower.Cloud.BallDensityBounds
import DiffusionLower.Cloud.L2PoincareExtension

/-!
# Genuine variance convergence under inward dilation

Continuity on the compact conditioning ball suffices. No convergence or
continuity of the original gradient is asserted or used.
-/

open MeasureTheory Metric InnerProductSpace Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

/-- A fixed positive inward dilation sequence, approaching one. -/
def inwardScale (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

theorem inwardScale_pos (n : ℕ) : 0 < inwardScale n := by
  have hden : 1 < (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h : ((n : ℝ) + 2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hden
  unfold inwardScale
  linarith

theorem inwardScale_lt_one (n : ℕ) : inwardScale n < 1 := by
  unfold inwardScale
  have h : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
  linarith

theorem tendsto_inwardScale : Tendsto inwardScale atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      one_div] using h
  change Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub h'

theorem smul_mem_closedBall {R a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {x : Euc m} (hx : x ∈ closedBall (0 : Euc m) R) :
    a • x ∈ closedBall (0 : Euc m) R := by
  have hxR : ‖x‖ ≤ R := by simpa using hx
  change ‖a • x - 0‖ ≤ R
  rw [sub_zero, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hxR

/-- Actual variances converge, using genuine square integrability from compact support. -/
theorem variance_dilation_tendsto {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (c : Euc m) {f : Euc m → ℝ} (hf : Continuous f) {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => ProbabilityTheory.variance (fun x => f (a n • x)) (ballCond c σ R))
      atTop (𝓝 (ProbabilityTheory.variance f (ballCond c σ R))) := by
  let μ := ballCond c σ R
  let := isProbabilityMeasure_ballCond hσ hR c
  have hmem : ∀ᵐ x ∂μ, x ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc m) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 (by simpa using hR.le))
  have hpoint (x : Euc m) : Tendsto (fun n => f (a n • x)) atTop (𝓝 (f x)) := by
    have h := hf.continuousAt.tendsto.comp (halim.smul_const x)
    simpa only [one_smul, Function.comp_def] using h
  have hmean : Tendsto (fun n => ∫ x, f (a n • x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_
      (integrable_const C) ?_ ?_
    · intro n
      exact (hf.comp (by fun_prop)).aestronglyMeasurable
    · intro n
      filter_upwards [hmem] with x hx
      exact hC _ (smul_mem_closedBall (ha n) (ha1 n) hx)
    · filter_upwards with x
      exact hpoint x
  have hsquare : Tendsto (fun n => ∫ x, (f (a n • x)) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (f x) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2) ?_
      (integrable_const (C ^ 2)) ?_ ?_
    · intro n
      exact ((hf.comp (by fun_prop)).pow 2).aestronglyMeasurable
    · intro n
      filter_upwards [hmem] with x hx
      have h := hC _ (smul_mem_closedBall (ha n) (ha1 n) hx)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · filter_upwards with x
      exact (hpoint x).pow 2
  have h := hsquare.sub (hmean.pow 2)
  have hfp : MemLp f 2 μ := memLp_continuous_ballCond hσ hR c hf
  have hgp (n : ℕ) : MemLp (fun x => f (a n • x)) 2 μ :=
    memLp_continuous_ballCond hσ hR c
      (hf.comp (show Continuous (fun x : Euc m => a n • x) by fun_prop))
  change Tendsto (fun n => ProbabilityTheory.variance (fun x => f (a n • x)) μ)
    atTop (𝓝 (ProbabilityTheory.variance f μ))
  rw [ProbabilityTheory.variance_eq_sub hfp]
  simp_rw [ProbabilityTheory.variance_eq_sub (hgp _)]
  simpa only [Pi.pow_apply] using h

end
end DiffusionLower.Cloud
