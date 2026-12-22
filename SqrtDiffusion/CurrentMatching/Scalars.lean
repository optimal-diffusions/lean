import DiffusionLower.Main.RevisedTradeoffScalars

/-! Exact scalar implications in Appendix M of main_github.tex.
These statements do not assert existence of an oracle algorithm or a minimax
bound; those require the corresponding source-facing upper/lower endpoints. -/
noncomputable section
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching

/-- Equation `eq:expanded-matching-range` implies the comparison used in
Corollary `cor:matching`, with exactly the exponent A/2. -/
theorem benchmark_comparison {d L Lsc X A : ℝ}
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hsc : 0 < Lsc) (hA : 0 ≤ A)
    (hmatch : min d Lsc ≤ L^A) :
    max (Real.sqrt d) X ≤ L^(A/2)*max 1 (max (Real.sqrt (d/Lsc)) X) :=
  DiffusionLower.RevisedPadding.matching_factor hd hL hsc hA hmatch

/-- The source's polylogarithmic matching factor follows from the two
rate bounds, preserving their explicit absolute constants. -/
theorem matching_factor_twelve {d L Lsc X A C q : ℝ}
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hsc : 0 < Lsc) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hmatch : min d Lsc ≤ L^A)
    (hUpper : q ≤ C*L^12*max (Real.sqrt d) X) :
    q ≤ C*L^(12+A/2)*max 1 (max (Real.sqrt (d/Lsc)) X) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h := mul_le_mul_of_nonneg_left (benchmark_comparison (X:=X) hd hL hsc hA hmatch)
    (mul_nonneg hC (pow_nonneg hL0.le 12))
  apply hUpper.trans
  convert h using 1
  rw [Real.rpow_add hL0, Real.rpow_ofNat]
  ring

/-- The three lower bounds combine without losing the common constant. -/
theorem general_query_lower {q c d Lsc esc eps : ℝ}
    (hOne : c ≤ q) (hWindow : c*Real.sqrt (d/Lsc) ≤ q)
    (hAccuracy : c*(d*esc^2/eps^2) ≤ q) (hc : 0 ≤ c) :
    c*max 1 (max (Real.sqrt (d/Lsc)) (d*esc^2/eps^2)) ≤ q := by
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_one]
  exact max_le hOne (max_le hWindow hAccuracy)

/-- The same assembly for actual expected query counts, including infinity. -/
theorem general_query_lower_extended {q : ℝ≥0∞} {c d Lsc esc eps : ℝ}
    (hOne : ENNReal.ofReal c ≤ q)
    (hWindow : ENNReal.ofReal (c*Real.sqrt (d/Lsc)) ≤ q)
    (hAccuracy : ENNReal.ofReal (c*(d*esc^2/eps^2)) ≤ q) (hc : 0 ≤ c) :
    ENNReal.ofReal (c*max 1 (max (Real.sqrt (d/Lsc)) (d*esc^2/eps^2))) ≤ q := by
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_one,
    ENNReal.ofReal_max, ENNReal.ofReal_max]
  exact max_le hOne (max_le hWindow hAccuracy)

end SqrtDiffusion.CurrentMatching
