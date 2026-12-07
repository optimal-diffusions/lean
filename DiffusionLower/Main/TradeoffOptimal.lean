import DiffusionLower.Model.OptimalCount
import DiffusionLower.Main.TradeoffLower

/-!
# Section 6's lower bounds for the actual minimax query counts

These are the lower halves of `cor:matching` and `cor:whole-companion-curve`,
as bounds on the actual ENNReal infimum over the original oracle algorithms.
At every universe `u` all seed spaces and all measurable structures in
`Type u` are allowed. No feasible sampler is assumed or manufactured here;
the upper halves of the two source corollaries remain separate obligations.
-/

open MeasureTheory
open scoped ENNReal
universe u

namespace DiffusionLower.TradeoffLower
noncomputable section

/-- The literal target-first minimax lower half of `cor:matching`. -/
theorem forward_optimal_matching_lower
    {d : ℕ} {D δ esc eps A : ℝ}
    (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ Combined.accuracyCutoff) (hA : 0 < A)
    (hlog : 1 + Real.log (D / esc) ≤ A * accuracyLog d δ eps) :
    ENNReal.ofReal (matchedLogConstant A * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps)) (D * esc ^ 2 / eps ^ 2))) ≤
        forwardOptimalCount.{u} d D δ esc eps := by
  apply le_forwardOptimalCount
  intro Ω mΩ
  let _ := mΩ
  intro μ hμ alg hterm hrisk
  let _ := hμ
  exact forward_matching_lower alg μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hA hlog hterm hrisk

/-- The same minimax lower bound in the other fixed KL direction. -/
theorem reverse_optimal_matching_lower
    {d : ℕ} {D δ esc eps A : ℝ}
    (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ Combined.accuracyCutoff) (hA : 0 < A)
    (hlog : 1 + Real.log (D / esc) ≤ A * accuracyLog d δ eps) :
    ENNReal.ofReal (matchedLogConstant A * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps)) (D * esc ^ 2 / eps ^ 2))) ≤
        reverseOptimalCount.{u} d D δ esc eps := by
  apply le_reverseOptimalCount
  intro Ω mΩ
  let _ := mΩ
  intro μ hμ alg hterm hrisk
  let _ := hμ
  exact reverse_matching_lower alg μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hA hlog hterm hrisk

/-- The literal target-first minimax lower half of `cor:whole-companion-curve`. -/
theorem forward_optimal_whole_curve_lower
    {d : ℕ} {D δ eps n h Camp c0 : ℝ}
    (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (heps1 : eps ≤ Combined.accuracyCutoff) (hh : 0 < h) (hc0 : 0 < c0)
    (hCamp : c0 ≤ Camp) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D) :
    ENNReal.ofReal (curveLowerConstant h Camp c0 * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (n / (accuracyLog d δ eps) ^ (2 * h)))) ≤
      forwardOptimalCount.{u} d D δ (curveScore d D δ eps n h Camp c0) eps := by
  apply le_forwardOptimalCount
  intro Ω mΩ
  let _ := mΩ
  intro μ hμ alg hterm hrisk
  let _ := hμ
  exact forward_whole_curve_lower alg μ hD hDd hδ hδ1 heps heps1 hh hc0 hCamp hn hnD hterm hrisk

/-- The output-first minimax lower half on the same full budget curve. -/
theorem reverse_optimal_whole_curve_lower
    {d : ℕ} {D δ eps n h Camp c0 : ℝ}
    (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (heps1 : eps ≤ Combined.accuracyCutoff) (hh : 0 < h) (hc0 : 0 < c0)
    (hCamp : c0 ≤ Camp) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D) :
    ENNReal.ofReal (curveLowerConstant h Camp c0 * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (n / (accuracyLog d δ eps) ^ (2 * h)))) ≤
      reverseOptimalCount.{u} d D δ (curveScore d D δ eps n h Camp c0) eps := by
  apply le_reverseOptimalCount
  intro Ω mΩ
  let _ := mΩ
  intro μ hμ alg hterm hrisk
  let _ := hμ
  exact reverse_whole_curve_lower alg μ hD hDd hδ hδ1 heps heps1 hh hc0 hCamp hn hnD hterm hrisk

end
end DiffusionLower.TradeoffLower
