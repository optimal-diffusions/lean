import SqrtDiffusion.November.ReverseSpacetimeDynkin

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology ContDiff
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "X" => ℝ × E

def unitDynkinBump (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : ContDiffBump (0:F) :=
  ⟨1,2,by norm_num,by norm_num⟩

def dynkinCutScale (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

/-- Value truncation at n+1, spatial and temporal truncation at (n+1)². -/
def dynkinCut (φ : X → ℝ) (n : ℕ) (p : X) : ℝ :=
  unitDynkinBump X ((dynkinCutScale n)^2 • p)*(unitDynkinBump ℝ (dynkinCutScale n*φ p)*φ p)

theorem dynkinCut_smooth (φ : X → ℝ) (hf : ContDiff ℝ 2 φ) (n : ℕ) :
    ContDiff ℝ 2 (dynkinCut φ n) ∧ HasCompactSupport (dynkinCut φ n) := by
  let c := dynkinCutScale n
  have h : 0<c := by dsimp [c,dynkinCutScale]; positivity
  exact ⟨((unitDynkinBump X).contDiff.comp ((contDiff_const (c := c^2)).smul contDiff_id)).mul
    (((unitDynkinBump ℝ).contDiff.comp ((contDiff_const (c := c)).mul hf)).mul hf),
    ((unitDynkinBump X).hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (c^2) (pow_ne_zero _ h.ne'))).mul_right⟩

theorem dynkinCut_eventually_path (φ : X → ℝ) (hf : Continuous φ) {a b : ℝ} (z : VectorPath a b ι) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Icc a b, dynkinCut φ n =ᶠ[𝓝 (u.val,z u)] φ := by
  let p := fun u : Icc a b ↦ (u.val,z u)
  have cp : Continuous p := continuous_subtype_val.prodMk z.continuous
  obtain ⟨K,hK⟩ := (isCompact_range cp).bddAbove_image continuous_norm.continuousOn
  obtain ⟨Q,hQ⟩ := (isCompact_range (hf.comp cp)).bddAbove_image continuous_norm.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_ge (max K Q)
  filter_upwards [eventually_ge_atTop N] with n hn u
  let c := dynkinCutScale n
  have hden : 0<(n:ℝ)+1 := by positivity
  have hc : 0<c := inv_pos.mpr hden
  have hc1 : c≤1 := (inv_le_one₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hi : ‖p u‖<(n:ℝ)+1 := by
    have := (hK (mem_image_of_mem _ (mem_range_self u))).trans ((le_max_left _ _).trans (hN.trans (Nat.cast_le.mpr hn)))
    linarith
  have hj : ‖φ (p u)‖<(n:ℝ)+1 := by
    have := (hQ (mem_image_of_mem _ (mem_range_self (f := φ ∘ p) u))).trans ((le_max_right _ _).trans (hN.trans (Nat.cast_le.mpr hn)))
    change ‖φ (p u)‖ ≤ (n:ℝ) at this
    linarith
  have hat : ‖c^2 • p u‖<1 := by
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    calc c^2 * ‖p u‖ ≤ c*‖p u‖ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc1)]) (norm_nonneg _)
         _ < 1 := by simpa only [c,dynkinCutScale,←div_eq_inv_mul,div_lt_one hden] using hi
  have hbt : ‖c*φ (p u)‖<1 := by
    rw [norm_mul,Real.norm_of_nonneg hc.le]
    simpa only [c,dynkinCutScale,←div_eq_inv_mul,div_lt_one hden] using hj
  have ca : Continuous (fun p : X ↦ c^2 • p) := (continuous_const (y := c^2)).smul continuous_id
  have cb : Continuous (fun p : X ↦ c*φ p) := continuous_const.mul hf
  have ha := (unitDynkinBump X).eventuallyEq_one_of_mem_ball
    (show c^2 • p u ∈ ball 0 1 by simpa only [mem_ball,dist_zero_right] using hat)
  have hb := (unitDynkinBump ℝ).eventuallyEq_one_of_mem_ball
    (show c*φ (p u) ∈ ball 0 1 by simpa only [mem_ball,dist_zero_right] using hbt)
  filter_upwards [ca.continuousAt.tendsto.eventually ha,cb.continuousAt.tendsto.eventually hb] with y ha' hb'
  change unitDynkinBump X (c^2 • y)*(unitDynkinBump ℝ (c*φ y)*φ y)=φ y
  change unitDynkinBump X (c^2 • y)=1 at ha'
  change unitDynkinBump ℝ (c*φ y)=1 at hb'
  rw [ha',hb',one_mul,one_mul]

theorem dynkinIncrement_eventually_eq (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ)
    (φ : X → ℝ) (hf : Continuous φ) {a b : ℝ} (hab : a≤b) (z : VectorPath a b ι) :
    ∀ᶠ n : ℕ in atTop, ∀ s t : Icc a b,
      dynkinIncrement (dynkinCut φ n) (spacetimeGenerator π₀ η (dynkinCut φ n)) hab s t z =
        dynkinIncrement φ (spacetimeGenerator π₀ η φ) hab s t z := by
  filter_upwards [dynkinCut_eventually_path φ hf z] with n hn s t
  unfold dynkinIncrement
  rw [(hn s).eq_of_nhds,(hn t).eq_of_nhds]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' := uIcc_subset_Icc s.2 t.2 hu
  dsimp only
  rw [forcingExtension_of_mem hab z hu']
  unfold spacetimeGenerator
  rw [(hn ⟨u,hu'⟩).fderiv_eq (𝕜 := ℝ),((hn ⟨u,hu'⟩).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

end SqrtDiffusion.November.SamePathPrefix
