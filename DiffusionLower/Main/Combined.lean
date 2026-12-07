import DiffusionLower.Main.Explicit
import DiffusionLower.Main.Polynomial
import DiffusionLower.SquareRoot.Main

/-! # Remainder-free explicit lower bounds, including the square-root term

Source `thm:explicit`, both `eq:explicit` and `eq:explicit-combined`.
The old explicit APIs are retained. Every quantitative supplier here is an
actual theorem for the constructed inputs and the original algorithm model.
-/

open MeasureTheory
open scoped ENNReal
universe u

namespace DiffusionLower.Combined
noncomputable section

def dimensionThreshold : ℝ := max Explicit.dimensionThreshold SquareRoot.dimensionThreshold
def accuracyCutoff : ℝ := min Explicit.accuracyCutoff (1/16)
def queryConstant : ℝ := min Explicit.queryConstant SquareRoot.queryConstant

theorem dimensionThreshold_ge_two : 2 ≤ dimensionThreshold :=
  Explicit.dimensionThreshold_ge_two.trans (le_max_left _ _)
theorem accuracyCutoff_pos : 0 < accuracyCutoff :=
  lt_min Explicit.accuracyCutoff_pos (by norm_num)
theorem queryConstant_pos : 0 < queryConstant :=
  lt_min Explicit.queryConstant_pos SquareRoot.queryConstant_pos

theorem uniformTV_le_of_forwardKL {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (heps : 0 ≤ eps)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    uniformTV A μ D δ esc ≤ eps := by
  refine Real.iSup_le (fun I => ?_) heps
  have hh := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    I.target (outputLaw A μ I) (eps ^ 2) (by positivity)
    ((forwardKL_le_uniform A μ D δ esc I).trans hrisk)
  rwa [Real.sqrt_sq heps] at hh

theorem uniformTV_le_of_reverseKL {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (heps : 0 ≤ eps)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    uniformTV A μ D δ esc ≤ eps := by
  refine Real.iSup_le (fun I => ?_) heps
  have hh := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    (outputLaw A μ I) I.target (eps ^ 2) (by positivity)
    ((reverseKL_le_uniform A μ D δ esc I).trans hrisk)
  rw [Real.sqrt_sq heps, SqrtDiffusion.totalVariationDistance_comm] at hh
  exact hh

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem forward_combined
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    esc ≤ Explicit.scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
    ENNReal.ofReal (queryConstant * max 1
      (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount A μ D δ esc := by
  have hbase := Explicit.forward_explicit A μ ((le_max_left _ _).trans hD) hDd
    hδ hδ1 hesc.le heps (heps1.trans (min_le_left _ _)) hterm hrisk
  have hTV := uniformTV_le_of_forwardKL A μ heps.le hrisk
  have hsquare := SquareRoot.intrinsic_query_lower_bound A μ ((le_max_right _ _).trans hD)
    hDd hδ hδ1 hesc hesc1 heps
    (show eps ≤ 1/8 from (heps1.trans (min_le_right _ _)).trans (by norm_num)) hterm hTV
  exact ⟨hbase.1, Main.combine_count_bounds hbase.2 hsquare⟩

theorem reverse_combined
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    esc ≤ Explicit.scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
    ENNReal.ofReal (queryConstant * max 1
      (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount A μ D δ esc := by
  have hbase := Explicit.reverse_explicit A μ ((le_max_left _ _).trans hD) hDd
    hδ hδ1 hesc.le heps (heps1.trans (min_le_left _ _)) hterm hrisk
  have hTV := uniformTV_le_of_reverseKL A μ heps.le hrisk
  have hsquare := SquareRoot.intrinsic_query_lower_bound A μ ((le_max_right _ _).trans hD)
    hDd hδ hδ1 hesc hesc1 heps
    (show eps ≤ 1/8 from (heps1.trans (min_le_right _ _)).trans (by norm_num)) hterm hTV
  exact ⟨hbase.1, Main.combine_count_bounds hbase.2 hsquare⟩

/-- The base necessary-accuracy/count conclusions retain the zero-score endpoint. -/
theorem forward_complete
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    esc ≤ Explicit.scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
    ENNReal.ofReal (queryConstant * max 1 (D * esc ^ 2 / eps ^ 2)) ≤ uniformCount A μ D δ esc ∧
    (0 < esc → ENNReal.ofReal (queryConstant * max 1
      (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount A μ D δ esc) := by
  have hbase := Explicit.forward_explicit A μ ((le_max_left _ _).trans hD) hDd
    hδ hδ1 hesc heps (heps1.trans (min_le_left _ _)) hterm hrisk
  refine ⟨hbase.1, ?_, fun hs =>
    (forward_combined A μ hD hDd hδ hδ1 hs hesc1 heps heps1 hterm hrisk).2⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))).trans hbase.2

theorem reverse_complete
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    esc ≤ Explicit.scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
    ENNReal.ofReal (queryConstant * max 1 (D * esc ^ 2 / eps ^ 2)) ≤ uniformCount A μ D δ esc ∧
    (0 < esc → ENNReal.ofReal (queryConstant * max 1
      (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount A μ D δ esc) := by
  have hbase := Explicit.reverse_explicit A μ ((le_max_left _ _).trans hD) hDd
    hδ hδ1 hesc heps (heps1.trans (min_le_left _ _)) hterm hrisk
  refine ⟨hbase.1, ?_, fun hs =>
    (reverse_combined A μ hD hDd hδ hδ1 hs hesc1 heps heps1 hterm hrisk).2⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))).trans hbase.2

/-- The complete source explicit theorem, including zero score error and both fixed KL directions. -/
theorem explicit_complete :
    ∃ d0 c C esc0 eps0 : ℝ, 0 < d0 ∧ 2 ≤ d0 ∧ 0 < c ∧ 0 < C ∧ 0 < esc0 ∧
      0 < eps0 ∧ eps0 ≤ 1/16 ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), d0 ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ esc0 → 0 < eps → eps ≤ eps0 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (Query d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ], TerminatesAS A μ D δ esc →
          (uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) →
            esc ≤ C * eps / Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
            ENNReal.ofReal (c * max 1 (D * esc ^ 2 / eps ^ 2)) ≤ uniformCount A μ D δ esc ∧
            (0 < esc → ENNReal.ofReal (c * max 1
              (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
                uniformCount A μ D δ esc)) ∧
          (uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) →
            esc ≤ C * eps / Real.sqrt (Ambiguity.ambiguityScale d D δ (eps ^ 2)) ∧
            ENNReal.ofReal (c * max 1 (D * esc ^ 2 / eps ^ 2)) ≤ uniformCount A μ D δ esc ∧
            (0 < esc → ENNReal.ofReal (c * max 1
              (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤
                uniformCount A μ D δ esc)) := by
  refine ⟨dimensionThreshold, queryConstant, Explicit.scoreCoefficient, 1, accuracyCutoff,
    by linarith [dimensionThreshold_ge_two], dimensionThreshold_ge_two,
    queryConstant_pos, Explicit.scoreCoefficient_pos, by norm_num,
    accuracyCutoff_pos, min_le_right _ _, ?_⟩
  intro d D δ esc eps hD hDd hδ hδ1 hesc hesc1 heps heps1 Ω _ A μ _ hterm
  exact ⟨fun hrisk => forward_complete A μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hterm hrisk,
    fun hrisk => reverse_complete A μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hterm hrisk⟩

end
end DiffusionLower.Combined
