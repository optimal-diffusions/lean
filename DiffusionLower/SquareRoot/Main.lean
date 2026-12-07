import DiffusionLower.SquareRoot.Transfer
import DiffusionLower.SquareRoot.Window
import DiffusionLower.SquareRoot.DimensionCalibration
import DiffusionLower.Reduction.FirstQuery

/-!
# The actual intrinsic informative-window lower bound

Source `thm:intrinsic-xp`, `eq:intrinsic-xp`. All fields, priors, private
witnesses, posterior tails and visibility bounds are actual proved objects.
No concentration, cutoff or transfer hypothesis remains in the theorem.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u
namespace DiffusionLower.SquareRoot
noncomputable section

/-- One absolute cutoff inherited from the proved common geometric calibration. -/
def dimensionThreshold : ℝ := Dense.dimensionThreshold

def queryConstant : ℝ := min (1/128) (min (moderateCountConstant sourceWindowConstant)
  ((1/128)/max 1 (degenerateSizeBound sourceModerateCoefficient)))

theorem dimensionThreshold_ge_two : 2 ≤ dimensionThreshold := Dense.dimensionThreshold_ge_two

theorem queryConstant_pos : 0 < queryConstant := by
  have hC : 0 < sourceWindowConstant := lt_of_lt_of_le (by norm_num) sourceWindowConstant_ge_one
  have hm := moderateCountConstant_pos hC
  unfold queryConstant
  exact lt_min (by norm_num) (lt_min hm (div_pos (by norm_num)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))

theorem queryConstant_le_first : queryConstant ≤ 1/128 := min_le_left _ _

theorem queryConstant_le_moderate : queryConstant ≤ moderateCountConstant sourceWindowConstant :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem queryConstant_le_degenerate : queryConstant ≤
    (1/128)/max 1 (degenerateSizeBound sourceModerateCoefficient) :=
  (min_le_right _ _).trans (min_le_right _ _)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The source square-root query theorem for arbitrary private randomness,
adaptive locations and variances, random stopping and uniform expected count. -/
theorem intrinsic_query_lower_bound
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc epsTV : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (_hepsTV0 : 0 < epsTV) (hepsTV1 : epsTV ≤ 1/8)
    (hterm : TerminatesAS A μ D δ esc) (hTV : uniformTV A μ D δ esc ≤ epsTV) :
    ENNReal.ofReal (queryConstant*max 1 (Real.sqrt (D/(1+Real.log (D/esc))))) ≤
      uniformCount A μ D δ esc := by
  have hd : 2 ≤ d := by exact_mod_cast dimensionThreshold_ge_two.trans (hD.trans hDd)
  have hD1 : 1 ≤ D := by linarith [dimensionThreshold_ge_two]
  have hfirst := first_query_tv_eighth A μ hd hD1 hδ hδ1 hterm hTV hepsTV1
  rw [mul_max_of_nonneg _ _ queryConstant_pos.le, ENNReal.ofReal_max]
  apply max_le
  · simpa only [mul_one] using (ENNReal.ofReal_le_ofReal queryConstant_le_first).trans hfirst
  · have hm := Dense.localDimension_pos_of_threshold hD
    have hC : 0 < sourceWindowConstant := lt_of_lt_of_le (by norm_num) sourceWindowConstant_ge_one
    by_cases hmod : logarithmicScale (Dense.localDimension D) esc ≤
        sourceModerateCoefficient*(Dense.localDimension D : ℝ)
    · have hwidth : 0 < windowWidth (Dense.localDimension D) esc sourceWindowConstant := by
        have hL := logarithmicScale_ge_one hm hesc hesc1
        have hmR : (0 : ℝ) < Dense.localDimension D := by exact_mod_cast (by omega : 0 < Dense.localDimension D)
        unfold windowWidth
        positivity
      have hcount := count_lower_bound_of_local_visibility A μ hD hDd hδ hδ1 hwidth hesc
        (fun q => hidden_revealing_probability_le hm hesc hesc1 hmod q) hterm hTV hepsTV1
      apply le_trans (ENNReal.ofReal_le_ofReal _) hcount
      change queryConstant*Real.sqrt (D/globalLogarithmicScale D esc) ≤ _
      exact (mul_le_mul_of_nonneg_right queryConstant_le_moderate (Real.sqrt_nonneg _)).trans
        (moderate_count_comparison hD hesc hesc1 hC)
    · have hS := degenerate_dimension_comparison hD hesc hesc1 sourceModerateCoefficient_pos
        (lt_of_not_ge hmod)
      apply le_trans (ENNReal.ofReal_le_ofReal _) hfirst
      change queryConstant*Real.sqrt (D/globalLogarithmicScale D esc) ≤ 1/128
      have hden : 0 < max 1 (degenerateSizeBound sourceModerateCoefficient) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      calc
        _ ≤ queryConstant*max 1 (degenerateSizeBound sourceModerateCoefficient) :=
          mul_le_mul_of_nonneg_left (hS.trans (le_max_right _ _)) queryConstant_pos.le
        _ ≤ ((1/128)/max 1 (degenerateSizeBound sourceModerateCoefficient))*
            max 1 (degenerateSizeBound sourceModerateCoefficient) :=
          mul_le_mul_of_nonneg_right queryConstant_le_degenerate hden.le
        _ = 1/128 := div_mul_cancel₀ _ hden.ne'

/-- One fixed choice of positive absolute constants works throughout the exact
source domain, without a lower precision cutoff or a finite-count premise. -/
theorem intrinsic_xp :
    ∃ d0 c : ℝ, 2 ≤ d0 ∧ 0 < c ∧
      ∀ (d : ℕ) (D δ esc epsTV : ℝ), d0 ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 → 0 < epsTV → epsTV ≤ 1/8 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (Query d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ], TerminatesAS A μ D δ esc →
          uniformTV A μ D δ esc ≤ epsTV →
          ENNReal.ofReal (c*max 1 (Real.sqrt (D/(1+Real.log (D/esc))))) ≤
            uniformCount A μ D δ esc := by
  refine ⟨dimensionThreshold, queryConstant, dimensionThreshold_ge_two, queryConstant_pos, ?_⟩
  intro d D δ esc epsTV hD hDd hδ hδ1 hesc hesc1 heps0 heps1 Ω _ A μ _ hterm hTV
  exact intrinsic_query_lower_bound A μ hD hDd hδ hδ1 hesc hesc1 heps0 heps1 hterm hTV

end
end DiffusionLower.SquareRoot
