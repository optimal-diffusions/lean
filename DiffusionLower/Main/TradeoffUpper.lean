import DiffusionLower.Companion.CalibratedParameters
import DiffusionLower.Companion.CalibratedSampler
import DiffusionLower.Main.TradeoffOptimal

/-!
# Absolute constants and actual upper minimax bounds for Section 6

The constants are fixed by the proved headline before any public data or
unknown input. Exact final-corollary contract: independent branch audit PASS,
coordinator root release. The concrete uniform witness is supplied by the
actual calibrated program, not assumed as an endpoint hypothesis.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
universe u

namespace DiffusionLower.TradeoffUpper
open Companion

def scoreConstant : ℝ := CalibratedParameters.cup
def scoreExponent : ℝ := CalibratedParameters.exponent
def countExponent : ℝ := (CalibratedParameters.countExp : ℝ)
def upperConstant : ℝ := CalibratedParameters.upperConstant
def matchingConstant : ℝ := upperConstant * max 1 ((scoreConstant⁻¹) ^ 2)
def matchingExponent : ℝ := 2 * scoreExponent + countExponent

theorem scoreConstant_pos : 0 < scoreConstant := CalibratedParameters.cup_pos
theorem scoreConstant_le_one : scoreConstant ≤ 1 := CalibratedParameters.cup_le_one
theorem scoreExponent_gt_half : 1 / 2 < scoreExponent := CalibratedParameters.exponent_gt_half
theorem scoreExponent_pos : 0 < scoreExponent := by linarith [scoreExponent_gt_half]
theorem countExponent_pos : 0 < countExponent := by
  unfold countExponent
  exact_mod_cast CalibratedParameters.countExp_pos
theorem upperConstant_pos : 0 < upperConstant := CalibratedParameters.upperConstant_pos
theorem matchingConstant_pos : 0 < matchingConstant :=
  mul_pos upperConstant_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
theorem matchingExponent_pos : 0 < matchingExponent := by
  unfold matchingExponent
  linarith [scoreExponent_pos, countExponent_pos]

/-- The advertised matching score gate implies the original lower precision
gate; it introduces no extra precision cutoff. -/
theorem matching_score_le_one {d : ℕ} {D delta eps esc : ℝ}
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16)
    (hscore : esc ≤ scoreConstant * eps / (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent) :
    esc ≤ 1 := by
  have hL := (TradeoffLower.accuracyLog_bounds hD hDd hdelta hdelta1 heps
    (show eps ≤ 1 by linarith)).1
  have hpow : 1 ≤ (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent :=
    Real.one_le_rpow hL scoreExponent_pos.le
  have hnum : scoreConstant * eps ≤ eps := mul_le_of_le_one_left heps.le scoreConstant_le_one
  have hdiv : scoreConstant * eps / (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent ≤ eps :=
    (div_le_iff₀ (by linarith : 0 < (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent)).mpr
      (hnum.trans (le_mul_of_one_le_right heps.le hpow))
  exact (hscore.trans hdiv).trans (by linarith)

/-- An actual original-model sampler supplies the upper bound on the literal
infimum over every private-seed space in the arbitrary universe. -/
theorem forward_optimal_companion_upper {d : ℕ} {D delta eps esc n : ℝ}
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hesc : 0 ≤ esc)
    (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hscore : esc ≤ scoreConstant * eps * Real.sqrt (n / D) /
      (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent) :
    forwardOptimalCount.{u} d D delta esc eps ≤
      ENNReal.ofReal (upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ countExponent) := by
  obtain ⟨Ω, mΩ, hw⟩ := Companion.CalibratedSampler.uniform_witness.{u}
    d D delta eps esc n hD hDd hdelta hdelta1 heps heps1 hesc hn hnD hscore
  let _ := mΩ
  obtain ⟨μ, hμ, alg, hhalts, hrisk, hcount⟩ := hw
  let _ := hμ
  have hterm : TerminatesAS alg μ D delta esc := by
    intro I
    have he : {seed | alg.Halts I.oracle seed} = Set.univ :=
      Set.eq_univ_of_forall (hhalts I.field)
    rw [he, Set.compl_univ, measure_empty]
  exact (forwardOptimalCount_le alg μ hterm hrisk).trans hcount

/-- The exact chosen real budget gives the logarithmic upper comparison,
including the zero advertised score-error case. -/
theorem forward_optimal_matching_upper {d : ℕ} {D delta eps esc : ℝ}
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hesc : 0 ≤ esc)
    (hscore : esc ≤ scoreConstant * eps / (TradeoffLower.accuracyLog d delta eps) ^ scoreExponent) :
    forwardOptimalCount.{u} d D delta esc eps ≤ ENNReal.ofReal
      (matchingConstant * (TradeoffLower.accuracyLog d delta eps) ^ matchingExponent *
        max (Real.sqrt D) (D * esc ^ 2 / eps ^ 2)) := by
  let L := TradeoffLower.accuracyLog d delta eps
  let n := Calibration.chosenBudget CalibratedParameters.envelope (CalibratedParameters.bExp : ℝ)
    D L eps esc
  have hL : 1 ≤ L := (TradeoffLower.accuracyLog_bounds hD hDd hdelta hdelta1 heps
    (show eps ≤ 1 by linarith)).1
  have hD1 : 1 ≤ D := by linarith
  have hb : 0 < (CalibratedParameters.bExp : ℝ) := by exact_mod_cast CalibratedParameters.bExp_pos
  have hbudget := Calibration.chosenBudget_range CalibratedParameters.envelope_ge_one hD1 hL heps hesc hscore
  have hgate := Calibration.chosenBudget_score_gate (b := (CalibratedParameters.bExp : ℝ))
    CalibratedParameters.envelope_ge_one hD1 hL heps hesc
  have hu := forward_optimal_companion_upper.{u} hD hDd hdelta hdelta1 heps heps1 hesc
    hbudget.1 hbudget.2 hgate
  have hc := Calibration.chosenBudget_count (C := CalibratedParameters.envelope)
    (b := (CalibratedParameters.bExp : ℝ)) (D := D) (L := L) (eps := eps) (esc := esc)
    (cu := countExponent) CalibratedParameters.envelope_ge_one hb hD1 hL
  apply hu.trans
  apply ENNReal.ofReal_le_ofReal
  have hmul := mul_le_mul_of_nonneg_left hc upperConstant_pos.le
  convert hmul using 1 <;>
    simp only [matchingConstant, matchingExponent, scoreConstant, scoreExponent,
      CalibratedParameters.cup, CalibratedParameters.exponent, L] <;> ring

end DiffusionLower.TradeoffUpper
