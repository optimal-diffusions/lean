import DiffusionLower.Main.Combined

/-!
# The lower halves of the Section 6 tradeoffs

Source: `cor:matching` and `cor:whole-companion-curve` in `main_lower.tex`.
These are unconditional lower bounds for every actual oracle algorithm, in
either fixed KL direction. They do not assert the companion upper bound or
the complete two-sided minimax corollaries. The contract was independently
reviewed by sec6_branch_audit and released by the coordinator on 2026-10-17.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.TradeoffLower
noncomputable section

/-- The literal logarithm `L_ε` used throughout Section 6. -/
def accuracyLog (d : ℕ) (δ eps : ℝ) : ℝ :=
  1 + Real.log (2 * (d : ℝ) / (Real.sqrt δ * eps))

/-- The lower-bound constant for `L_sc ≤ A L_ε`. -/
def matchedLogConstant (A : ℝ) : ℝ :=
  Combined.queryConstant * min 1 (1 / Real.sqrt A)

theorem matchedLogConstant_pos {A : ℝ} (hA : 0 < A) :
    0 < matchedLogConstant A := by
  unfold matchedLogConstant
  exact mul_pos Combined.queryConstant_pos (lt_min zero_lt_one (by positivity))

/-- Basic bounds for the literal accuracy logarithm, with no precision cutoff. -/
theorem accuracyLog_bounds {d : ℕ} {D δ eps : ℝ}
    (hD : 2 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1) :
    1 ≤ accuracyLog d δ eps ∧
      Real.log D ≤ accuracyLog d δ eps - 1 ∧
      -Real.log eps ≤ accuracyLog d δ eps - 1 := by
  have hd : 2 ≤ (d : ℝ) := hD.trans hDd
  have hD0 : 0 < D := by linarith
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hs1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hden : 0 < Real.sqrt δ * eps := mul_pos hs0 heps
  have hden1 : Real.sqrt δ * eps ≤ 1 := by nlinarith
  have hratioD : D ≤ 2 * (d : ℝ) / (Real.sqrt δ * eps) := by
    apply (le_div_iff₀ hden).mpr
    have := mul_le_mul_of_nonneg_left hden1 hD0.le
    nlinarith
  have hratio1 : 1 ≤ 2 * (d : ℝ) / (Real.sqrt δ * eps) :=
    (by linarith : (1 : ℝ) ≤ D).trans hratioD
  have hinv : 1 / eps ≤ 2 * (d : ℝ) / (Real.sqrt δ * eps) := by
    apply (div_le_div_iff₀ heps hden).mpr
    have : Real.sqrt δ ≤ 2 * (d : ℝ) := by linarith
    nlinarith
  have hlogD := Real.log_le_log hD0 hratioD
  have hlogeps := Real.log_le_log (one_div_pos.mpr heps) hinv
  rw [Real.log_div one_ne_zero heps.ne', Real.log_one, zero_sub] at hlogeps
  exact ⟨by simpa [accuracyLog] using Real.log_nonneg hratio1,
    by simpa [accuracyLog] using hlogD, by simpa [accuracyLog] using hlogeps⟩

private theorem scale_max_bound {a S R T : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hS : a * S ≤ T) (hR : 0 ≤ R) :
    a * max 1 (max S R) ≤ max 1 (max T R) := by
  rw [mul_max_of_nonneg _ _ ha, mul_one, mul_max_of_nonneg _ _ ha]
  exact max_le (ha1.trans (le_max_left _ _))
    (max_le (hS.trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((mul_le_of_le_one_left hR ha1).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Replace the precision logarithm by the accuracy logarithm in the actual
three-term lower bound. The mass term and the constant term are retained. -/
theorem matched_log_count {D esc eps L A : ℝ} {q : ℝ≥0∞}
    (hD : 1 ≤ D) (hesc : 0 < esc) (hesc1 : esc ≤ 1) (heps : 0 < eps)
    (hL : 0 < L) (hA : 0 < A)
    (hlog : 1 + Real.log (D / esc) ≤ A * L)
    (hcount : ENNReal.ofReal (Combined.queryConstant * max 1
      (max (Real.sqrt (D / (1 + Real.log (D / esc)))) (D * esc ^ 2 / eps ^ 2))) ≤ q) :
    ENNReal.ofReal (matchedLogConstant A *
      max 1 (max (Real.sqrt (D / L)) (D * esc ^ 2 / eps ^ 2))) ≤ q := by
  have hD0 : 0 ≤ D := by linarith
  have _hAL : 0 < A * L := mul_pos hA hL
  have hLs := Main.precisionLog_pos hD hesc hesc1
  have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hD0 hLs hlog)
  have heq : Real.sqrt (D / (A * L)) =
      (1 / Real.sqrt A) * Real.sqrt (D / L) := by
    rw [Real.sqrt_div hD0, Real.sqrt_mul hA.le, Real.sqrt_div hD0]
    ring
  rw [heq] at hs
  have ha : 0 ≤ min 1 (1 / Real.sqrt A) := le_min (by norm_num) (by positivity)
  have hS : min 1 (1 / Real.sqrt A) * Real.sqrt (D / L) ≤
      Real.sqrt (D / (1 + Real.log (D / esc))) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans hs
  have hb := scale_max_bound ha (min_le_left _ _) hS
    (show 0 ≤ D * esc ^ 2 / eps ^ 2 by positivity)
  refine (ENNReal.ofReal_le_ofReal ?_).trans hcount
  unfold matchedLogConstant
  nlinarith [mul_le_mul_of_nonneg_left hb Combined.queryConstant_pos.le]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The forward-KL lower half of `cor:matching`, for every actual algorithm. -/
theorem forward_matching_lower
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps A : ℝ} (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ Combined.accuracyCutoff) (hA : 0 < A)
    (hlog : 1 + Real.log (D / esc) ≤ A * accuracyLog d δ eps)
    (hterm : TerminatesAS alg μ D δ esc)
    (hrisk : uniformForwardKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    ENNReal.ofReal (matchedLogConstant A * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps)) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount alg μ D δ esc := by
  have hD2 := Combined.dimensionThreshold_ge_two.trans hD
  have hep1 : eps ≤ 1 := (heps1.trans (min_le_right _ _)).trans (by norm_num)
  have hL := (accuracyLog_bounds hD2 hDd hδ hδ1 heps hep1).1
  exact matched_log_count (by linarith) hesc hesc1 heps (by linarith) hA hlog
    (Combined.forward_combined alg μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hterm hrisk).2

/-- The reverse-KL lower half of `cor:matching`, for every actual algorithm. -/
theorem reverse_matching_lower
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps A : ℝ} (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ Combined.accuracyCutoff) (hA : 0 < A)
    (hlog : 1 + Real.log (D / esc) ≤ A * accuracyLog d δ eps)
    (hterm : TerminatesAS alg μ D δ esc)
    (hrisk : uniformReverseKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    ENNReal.ofReal (matchedLogConstant A * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps)) (D * esc ^ 2 / eps ^ 2))) ≤
        uniformCount alg μ D δ esc := by
  have hD2 := Combined.dimensionThreshold_ge_two.trans hD
  have hep1 : eps ≤ 1 := (heps1.trans (min_le_right _ _)).trans (by norm_num)
  have hL := (accuracyLog_bounds hD2 hDd hδ hδ1 heps hep1).1
  exact matched_log_count (by linarith) hesc hesc1 heps (by linarith) hA hlog
    (Combined.reverse_combined alg μ hD hDd hδ hδ1 hesc hesc1 heps heps1 hterm hrisk).2

/-- The advertised amplification curve, with the literal Section 6 logarithm. -/
def curveAmplification (d : ℕ) (D δ eps n h Camp : ℝ) : ℝ :=
  Camp * Real.sqrt (D / n) * (accuracyLog d δ eps) ^ h

def curveScore (d : ℕ) (D δ eps n h Camp c0 : ℝ) : ℝ :=
  c0 * eps / curveAmplification d D δ eps n h Camp

def curveLogFactor (h Camp c0 : ℝ) : ℝ :=
  4 + h + |Real.log (Camp / c0)|

def curveLowerConstant (h Camp c0 : ℝ) : ℝ :=
  matchedLogConstant (curveLogFactor h Camp c0) * min 1 (c0 ^ 2 / Camp ^ 2)

theorem curveLogFactor_pos {h Camp c0 : ℝ} (hh : 0 < h) :
    0 < curveLogFactor h Camp c0 := by
  unfold curveLogFactor
  linarith [abs_nonneg (Real.log (Camp / c0))]

theorem curveLowerConstant_pos {h Camp c0 : ℝ}
    (hh : 0 < h) (hc0 : 0 < c0) (hCamp : c0 ≤ Camp) :
    0 < curveLowerConstant h Camp c0 := by
  have hCamp0 : 0 < Camp := hc0.trans_le hCamp
  unfold curveLowerConstant
  exact mul_pos (matchedLogConstant_pos (curveLogFactor_pos hh))
    (lt_min zero_lt_one (by positivity))

/-- All scalar gates and the exact mass term on the literal amplification curve.
The logarithmic estimate is proved here, rather than assumed by the consumer. -/
theorem curve_parameters {d : ℕ} {D δ eps n h Camp c0 : ℝ}
    (hD : 2 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (hh : 0 < h)
    (hc0 : 0 < c0) (hCamp : c0 ≤ Camp) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D) :
    0 < curveScore d D δ eps n h Camp c0 ∧
      curveScore d D δ eps n h Camp c0 ≤ 1 ∧
      1 + Real.log (D / curveScore d D δ eps n h Camp c0) ≤
        curveLogFactor h Camp c0 * accuracyLog d δ eps ∧
      D * curveScore d D δ eps n h Camp c0 ^ 2 / eps ^ 2 =
        (c0 ^ 2 / Camp ^ 2) * (n / (accuracyLog d δ eps) ^ (2 * h)) := by
  let L := accuracyLog d δ eps
  have hLb := accuracyLog_bounds hD hDd hδ hδ1 heps heps1
  have hL1 : 1 ≤ L := hLb.1
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hsD : 1 ≤ Real.sqrt D := by
    have := Real.sq_sqrt hD0.le
    have := Real.sqrt_nonneg D
    nlinarith
  have hn1 : 1 ≤ n := hsD.trans hn
  have hn0 : 0 < n := by linarith
  have hratio : 1 ≤ D / n := (le_div_iff₀ hn0).mpr (by simpa using hnD)
  have hs : 1 ≤ Real.sqrt (D / n) := by
    have := Real.sq_sqrt (show 0 ≤ D / n by positivity)
    have := Real.sqrt_nonneg (D / n)
    nlinarith
  have hsp : 0 < Real.sqrt (D / n) := by linarith
  have hpow : 1 ≤ L ^ h := Real.one_le_rpow hL1 hh.le
  have hpow0 : 0 < L ^ h := by positivity
  have hC : 0 < Camp := hc0.trans_le hCamp
  have hB : 0 < curveAmplification d D δ eps n h Camp := by
    unfold curveAmplification
    change 0 < Camp * Real.sqrt (D / n) * L ^ h
    positivity
  have hcB : c0 ≤ curveAmplification d D δ eps n h Camp := by
    unfold curveAmplification
    change c0 ≤ Camp * Real.sqrt (D / n) * L ^ h
    have h1 := mul_le_mul_of_nonneg_left hs hC.le
    have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hsp.le)
    nlinarith
  have hscore : 0 < curveScore d D δ eps n h Camp c0 := by
    unfold curveScore
    positivity
  have hscoreE : curveScore d D δ eps n h Camp c0 ≤ eps := by
    unfold curveScore
    apply (div_le_iff₀ hB).mpr
    nlinarith
  refine ⟨hscore, hscoreE.trans heps1, ?_, ?_⟩
  · have hexpand : Real.log (D / curveScore d D δ eps n h Camp c0) =
        Real.log D + Real.log (Camp / c0) + Real.log (D / n) / 2 +
          h * Real.log L - Real.log eps := by
      unfold curveScore curveAmplification
      change Real.log (D / (c0 * eps / (Camp * Real.sqrt (D / n) * L ^ h))) = _
      rw [Real.log_div hD0.ne' (div_pos (mul_pos hc0 heps)
        (mul_pos (mul_pos hC hsp) hpow0)).ne',
        Real.log_div (mul_pos hc0 heps).ne' (mul_pos (mul_pos hC hsp) hpow0).ne',
        Real.log_mul hc0.ne' heps.ne',
        Real.log_mul (mul_pos hC hsp).ne' hpow0.ne',
        Real.log_mul hC.ne' hsp.ne', Real.log_sqrt (div_nonneg hD0.le hn0.le),
        Real.log_rpow hL0, Real.log_div hC.ne' hc0.ne']
      ring
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlogratio : Real.log (D / n) ≤ Real.log D := by
      rw [Real.log_div hD0.ne' hn0.ne']
      linarith
    have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    have hlogC : Real.log (Camp / c0) ≤ |Real.log (Camp / c0)| := le_abs_self _
    have hconst : |Real.log (Camp / c0)| ≤ |Real.log (Camp / c0)| * L := by
      nlinarith [abs_nonneg (Real.log (Camp / c0))]
    rw [hexpand]
    change 1 + (Real.log D + Real.log (Camp / c0) + Real.log (D / n) / 2 +
      h * Real.log L - Real.log eps) ≤ (4 + h + |Real.log (Camp / c0)|) * L
    have hld : Real.log D ≤ L - 1 := hLb.2.1
    have hle : -Real.log eps ≤ L - 1 := hLb.2.2
    nlinarith [mul_le_mul_of_nonneg_left hlogL hh.le]
  · have hsquare := Real.sq_sqrt (show 0 ≤ D / n by positivity)
    have hpow2 : L ^ (2 * h) = (L ^ h) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_comm (2 : ℝ) h] using
        (Real.rpow_mul_natCast hL0.le h 2)
    have hsquare' : n * Real.sqrt (D / n) ^ 2 = D := by
      rw [hsquare]
      field_simp
    unfold curveScore curveAmplification
    change D * (c0 * eps / (Camp * Real.sqrt (D / n) * L ^ h)) ^ 2 / eps ^ 2 =
      (c0 ^ 2 / Camp ^ 2) * (n / L ^ (2 * h))
    rw [hpow2]
    field_simp
    nlinarith [hsquare']

private theorem curve_max_comparison {k S R : ℝ}
    (hk : 0 ≤ k) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    min 1 k * max 1 (max S R) ≤ max 1 (max S (k * R)) := by
  have ha : 0 ≤ min 1 k := le_min (by norm_num) hk
  rw [mul_max_of_nonneg _ _ ha, mul_one, mul_max_of_nonneg _ _ ha]
  exact max_le ((min_le_left _ _).trans (le_max_left _ _))
    (max_le (((mul_le_of_le_one_left hS (min_le_left _ _))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hR).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

private theorem curve_count_of_matching {d : ℕ} {D δ eps n h Camp c0 : ℝ} {q : ℝ≥0∞}
    (hh : 0 < h) (hn0 : 0 < n) (hL : 0 < accuracyLog d δ eps)
    (hmass : D * curveScore d D δ eps n h Camp c0 ^ 2 / eps ^ 2 =
      (c0 ^ 2 / Camp ^ 2) * (n / (accuracyLog d δ eps) ^ (2 * h)))
    (hcount : ENNReal.ofReal (matchedLogConstant (curveLogFactor h Camp c0) * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (D * curveScore d D δ eps n h Camp c0 ^ 2 / eps ^ 2))) ≤ q) :
    ENNReal.ofReal (curveLowerConstant h Camp c0 * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (n / (accuracyLog d δ eps) ^ (2 * h)))) ≤ q := by
  rw [hmass] at hcount
  have hk : 0 ≤ c0 ^ 2 / Camp ^ 2 := by positivity
  have hR : 0 ≤ n / (accuracyLog d δ eps) ^ (2 * h) := by positivity
  have hb := curve_max_comparison hk (Real.sqrt_nonneg (D / accuracyLog d δ eps)) hR
  have hc : 0 < matchedLogConstant (curveLogFactor h Camp c0) :=
    matchedLogConstant_pos (curveLogFactor_pos hh)
  refine (ENNReal.ofReal_le_ofReal ?_).trans hcount
  unfold curveLowerConstant
  nlinarith [mul_le_mul_of_nonneg_left hb hc.le]

/-- The forward-KL lower half of `cor:whole-companion-curve` at every budget
in the original interval, with its logarithmic gate derived from that interval. -/
theorem forward_whole_curve_lower
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ eps n h Camp c0 : ℝ} (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (heps1 : eps ≤ Combined.accuracyCutoff) (hh : 0 < h) (hc0 : 0 < c0)
    (hCamp : c0 ≤ Camp) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hterm : TerminatesAS alg μ D δ (curveScore d D δ eps n h Camp c0))
    (hrisk : uniformForwardKL alg μ D δ (curveScore d D δ eps n h Camp c0) ≤
      ENNReal.ofReal (eps ^ 2)) :
    ENNReal.ofReal (curveLowerConstant h Camp c0 * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (n / (accuracyLog d δ eps) ^ (2 * h)))) ≤
      uniformCount alg μ D δ (curveScore d D δ eps n h Camp c0) := by
  have hD2 := Combined.dimensionThreshold_ge_two.trans hD
  have hep1 : eps ≤ 1 := (heps1.trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨hscore, hscore1, hlog, hmass⟩ :=
    curve_parameters hD2 hDd hδ hδ1 heps hep1 hh hc0 hCamp hn hnD
  have hn0 : 0 < n := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < D)).trans_le hn
  have hL : 0 < accuracyLog d δ eps := by
    linarith [(accuracyLog_bounds hD2 hDd hδ hδ1 heps hep1).1]
  exact curve_count_of_matching hh hn0 hL hmass
    (forward_matching_lower alg μ hD hDd hδ hδ1 hscore hscore1 heps heps1
      (curveLogFactor_pos hh) hlog hterm hrisk)

/-- The reverse-KL lower half of `cor:whole-companion-curve`, with the same
constants and without a companion-sampler assumption. -/
theorem reverse_whole_curve_lower
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ eps n h Camp c0 : ℝ} (hD : Combined.dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (heps : 0 < eps)
    (heps1 : eps ≤ Combined.accuracyCutoff) (hh : 0 < h) (hc0 : 0 < c0)
    (hCamp : c0 ≤ Camp) (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hterm : TerminatesAS alg μ D δ (curveScore d D δ eps n h Camp c0))
    (hrisk : uniformReverseKL alg μ D δ (curveScore d D δ eps n h Camp c0) ≤
      ENNReal.ofReal (eps ^ 2)) :
    ENNReal.ofReal (curveLowerConstant h Camp c0 * max 1
      (max (Real.sqrt (D / accuracyLog d δ eps))
        (n / (accuracyLog d δ eps) ^ (2 * h)))) ≤
      uniformCount alg μ D δ (curveScore d D δ eps n h Camp c0) := by
  have hD2 := Combined.dimensionThreshold_ge_two.trans hD
  have hep1 : eps ≤ 1 := (heps1.trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨hscore, hscore1, hlog, hmass⟩ :=
    curve_parameters hD2 hDd hδ hδ1 heps hep1 hh hc0 hCamp hn hnD
  have hn0 : 0 < n := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < D)).trans_le hn
  have hL : 0 < accuracyLog d δ eps := by
    linarith [(accuracyLog_bounds hD2 hDd hδ hδ1 heps hep1).1]
  exact curve_count_of_matching hh hn0 hL hmass
    (reverse_matching_lower alg μ hD hDd hδ hδ1 hscore hscore1 heps heps1
      (curveLogFactor_pos hh) hlog hterm hrisk)

end
end DiffusionLower.TradeoffLower
