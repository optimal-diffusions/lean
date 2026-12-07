import DiffusionLower.Dense.Parameters

/-!
# Exact scalar and extended-valued calibration for the dense construction

Source: `thm:accuracy-dependent` and `prop:kl-profile`. These arithmetic
lemmas do not assume any statistical estimate. Actual admissible inputs and
reference transfer are instantiated separately by `Dense.Main`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace DiffusionLower.Dense
noncomputable section

/-- Accuracy squared together with the actual exponentially small remainder. -/
def calibratedEnergy (D eps : ℝ) : ℝ := eps^2 + remainder D

theorem calibratedEnergy_pos (D eps : ℝ) : 0 < calibratedEnergy D eps := by
  unfold calibratedEnergy
  nlinarith [sq_nonneg eps, remainder_pos D]

theorem calibratedMass_eq (D eps : ℝ) :
    calibratedMass D eps = 32*calibratedEnergy D eps := rfl

/-- The dense threshold is chosen from the advertised score tolerance. -/
def calibratedK (D esc eps : ℝ) : ℝ :=
  D*esc^2/(scoreConstant*(calibratedMass D eps)^2)

theorem calibratedK_nonneg {D esc eps : ℝ} (hD : dimensionThreshold ≤ D) :
    0 ≤ calibratedK D esc eps := by
  unfold calibratedK
  exact div_nonneg (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc))
    (mul_nonneg scoreConstant_pos.le (sq_nonneg _))

theorem calibratedK_score {D esc eps : ℝ} (hD : dimensionThreshold ≤ D) :
    scoreConstant*(calibratedMass D eps)^2*calibratedK D esc eps/D = esc^2 := by
  have hD0 := (dimension_pos_of_threshold hD).ne'
  have hC := scoreConstant_pos.ne'
  have hb := (calibratedMass_pos D eps).ne'
  unfold calibratedK
  field_simp

/-- The coefficient obtained from the explicit source constants32 and24. -/
def denseQueryConstant : ℝ := 1/(24*scoreConstant*32)

/-- The same absolute constant is used for the first-query and dense branches. -/
def queryConstant : ℝ := min (1/8) denseQueryConstant

theorem denseQueryConstant_pos : 0 < denseQueryConstant := by
  unfold denseQueryConstant
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) scoreConstant_pos) (by norm_num))

theorem queryConstant_pos : 0 < queryConstant :=
  lt_min (by norm_num) denseQueryConstant_pos

theorem queryConstant_le_eighth : queryConstant ≤ 1/8 := min_le_left _ _
theorem queryConstant_le_dense : queryConstant ≤ denseQueryConstant := min_le_right _ _

theorem calibrated_count_identity (D esc eps : ℝ) :
    calibratedMass D eps*calibratedK D esc eps/24 =
      denseQueryConstant*(D*esc^2/calibratedEnergy D eps) := by
  have hC := scoreConstant_pos.ne'
  have hE := (calibratedEnergy_pos D eps).ne'
  unfold calibratedK denseQueryConstant
  rw [calibratedMass_eq]
  field_simp

theorem calibrated_separation (D eps : ℝ) : eps^2 < calibratedMass D eps/16 := by
  rw [calibratedMass_eq]
  unfold calibratedEnergy
  nlinarith [sq_nonneg eps, remainder_pos D]

/-- A count below the dense threshold makes the actual transfer's numerical
reference mass at most beta/4. Counts are allowed to be infinite. -/
theorem calibrated_transfer_bound {D esc eps : ℝ} {q : ℝ≥0∞}
    (hK : 1 ≤ calibratedK D esc eps)
    (hq : q ≤ ENNReal.ofReal (calibratedMass D eps*calibratedK D esc eps/24)) :
    ENNReal.ofReal (3/calibratedK D esc eps)*q + ENNReal.ofReal (remainder D) ≤
      ENNReal.ofReal (calibratedMass D eps/4) := by
  have hk : 0 < calibratedK D esc eps := by linarith
  have hb := calibratedMass_pos D eps
  have hd := remainder_le_calibratedMass_div D eps
  calc
    _ ≤ ENNReal.ofReal (3/calibratedK D esc eps)*
        ENNReal.ofReal (calibratedMass D eps*calibratedK D esc eps/24) +
        ENNReal.ofReal (remainder D) := add_le_add (mul_le_mul_right hq _) le_rfl
    _ = ENNReal.ofReal (calibratedMass D eps/8 + remainder D) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (remainder_pos D).le]
      congr 1
      field_simp
      ring
    _ ≤ ENNReal.ofReal (calibratedMass D eps/4) := ENNReal.ofReal_le_ofReal (by linarith)

/-- In the small-K branch the dense contribution already fits below one
first-query constant. No division by K is used. -/
theorem calibrated_small_K {D esc eps : ℝ} (hD : dimensionThreshold ≤ D)
    (hK : calibratedK D esc eps < 1)
    (hb : calibratedMass D eps ≤ 1/4) :
    queryConstant*(D*esc^2/calibratedEnergy D eps) ≤ 1/8 := by
  have hT : 0 ≤ D*esc^2/calibratedEnergy D eps :=
    div_nonneg (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc))
      (calibratedEnergy_pos D eps).le
  have hk0 := calibratedK_nonneg (esc := esc) (eps := eps) hD
  have hprod : calibratedMass D eps*calibratedK D esc eps/24 ≤ 1/8 := by
    nlinarith [calibratedMass_pos D eps]
  exact (mul_le_mul_of_nonneg_right queryConstant_le_dense hT).trans
    ((calibrated_count_identity D esc eps).symm ▸ hprod)

/-- Joining the first-query bound and the dense contribution works directly
in ENNReal, with no finiteness premise on the count. -/
theorem calibrated_max_count {D esc eps : ℝ} {q : ℝ≥0∞}
    (hfirst : ENNReal.ofReal (1/8) ≤ q)
    (hdense : ENNReal.ofReal (queryConstant*(D*esc^2/calibratedEnergy D eps)) ≤ q) :
    ENNReal.ofReal (queryConstant*max 1 (D*esc^2/calibratedEnergy D eps)) ≤ q := by
  rw [mul_max_of_nonneg _ _ queryConstant_pos.le, ENNReal.ofReal_max]
  exact max_le ((ENNReal.ofReal_le_ofReal (by simpa using queryConstant_le_eighth)).trans hfirst) hdense

/-- If the remainder is below accuracy squared, only a factor two is lost
in the count bound, including its constant branch. -/
theorem count_without_remainder {S eps Delta c : ℝ} (hS : 0 ≤ S)
    (heps : 0 < eps) (hDelta : 0 < Delta) (hd : Delta ≤ eps^2) (hc : 0 ≤ c) :
    (c/2)*max 1 (S/eps^2) ≤ c*max 1 (S/(eps^2+Delta)) := by
  have he : 0 < eps^2 := sq_pos_of_pos heps
  have hE : 0 < eps^2+Delta := by positivity
  have hratio : S/eps^2 ≤ 2*(S/(eps^2+Delta)) := by
    apply (div_le_iff₀ he).mpr
    have hpos : 0 ≤ S/(eps^2+Delta) := div_nonneg hS hE.le
    have hmul := mul_le_mul_of_nonneg_left (show eps^2+Delta ≤ 2*eps^2 by linarith) hpos
    have heq : S/(eps^2+Delta)*(eps^2+Delta) = S := div_mul_cancel₀ S hE.ne'
    nlinarith
  have hm1 := le_max_left (1 : ℝ) (S/(eps^2+Delta))
  have hm2 := le_max_right (1 : ℝ) (S/(eps^2+Delta))
  have hmax : max 1 (S/eps^2) ≤ 2*max 1 (S/(eps^2+Delta)) :=
    max_le (by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_left hmax (div_nonneg hc (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith

/-- The risk coefficient is fixed before seeing any algorithm or risk. -/
def riskConstant : ℝ := min queryConstant (accuracyCutoff^2)

theorem riskConstant_pos : 0 < riskConstant :=
  lt_min queryConstant_pos (sq_pos_of_pos accuracyCutoff_pos)

theorem riskConstant_le_query : riskConstant ≤ queryConstant := min_le_left _ _
theorem riskConstant_le_accuracy_sq : riskConstant ≤ accuracyCutoff^2 := min_le_right _ _

/-- Pure real/ENNReal risk inversion. The only count information is the
explicit numerical accuracy/count implication. Finite q is required before
its real value is used; risk itself may be infinite or zero. The midpoint
square-root choice treats zero risk without invoking a zero-accuracy theorem. -/
theorem risk_lower_of_accuracy_count {q r : ℝ≥0∞} {S Delta c a k : ℝ}
    (hq : q ≠ ∞) (hS : 0 ≤ S) (hDelta : 0 < Delta)
    (_hc : 0 ≤ c) (ha : 0 < a) (hk : 0 ≤ k) (hkc : k ≤ c) (hka : k ≤ a^2)
    (hquery : ∀ eps : ℝ, 0 < eps → eps ≤ a → r ≤ ENNReal.ofReal (eps^2) →
      ENNReal.ofReal (c*(S/(eps^2+Delta))) ≤ q) :
    ENNReal.ofReal (k*min 1 (S/(q.toReal+1))-Delta) ≤ r := by
  by_contra hnot
  have hr : r < ENNReal.ofReal (k*min 1 (S/(q.toReal+1))-Delta) := lt_of_not_ge hnot
  have hrfin : r ≠ ∞ := ne_top_of_lt hr
  have hqr : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hrr : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  let z := k*min 1 (S/(q.toReal+1))-Delta
  have hz : r.toReal < z := by
    have hpos : 0 < z := ENNReal.ofReal_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ r).trans_lt hr)
    have h := (ENNReal.toReal_lt_toReal hrfin ENNReal.ofReal_ne_top).mpr hr
    change r.toReal < (ENNReal.ofReal z).toReal at h
    rwa [ENNReal.toReal_ofReal hpos.le] at h
  have hzpos : 0 < z := lt_of_le_of_lt hrr hz
  have hzle : z ≤ a^2 := by
    have hmin := mul_le_mul_of_nonneg_left (min_le_left 1 (S/(q.toReal+1))) hk
    dsimp [z]
    nlinarith
  let eps := Real.sqrt ((r.toReal+z)/2)
  have hmid : 0 < (r.toReal+z)/2 := by positivity
  have heps : 0 < eps := Real.sqrt_pos.mpr hmid
  have hepssq : eps^2 = (r.toReal+z)/2 := Real.sq_sqrt hmid.le
  have hepsa : eps ≤ a := by
    have hep0 := Real.sqrt_nonneg ((r.toReal+z)/2)
    nlinarith
  have hreps : r ≤ ENNReal.ofReal (eps^2) := by
    rw [← ENNReal.ofReal_toReal hrfin]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hcount := hquery eps heps hepsa hreps
  have hcountReal : c*(S/(eps^2+Delta)) ≤ q.toReal := by
    rw [← ENNReal.ofReal_toReal hq] at hcount
    exact (ENNReal.ofReal_le_ofReal_iff hqr).mp hcount
  have hden : 0 < eps^2+Delta := by nlinarith [sq_nonneg eps]
  have hbound : c*S ≤ (q.toReal+1)*(eps^2+Delta) := by
    have h := (div_le_iff₀ hden).mp (show c*S/(eps^2+Delta) ≤ q.toReal by
      simpa only [mul_div_assoc] using hcountReal)
    nlinarith
  have hscale : k*min 1 (S/(q.toReal+1)) ≤ c*S/(q.toReal+1) := by
    calc
      _ ≤ k*(S/(q.toReal+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk
      _ ≤ c*(S/(q.toReal+1)) := mul_le_mul_of_nonneg_right hkc (by positivity)
      _ = _ := by ring
  have hcz : z+Delta ≤ eps^2+Delta := by
    have hbdiv : c*S/(q.toReal+1) ≤ eps^2+Delta :=
      (div_le_iff₀ (by positivity : 0 < q.toReal+1)).mpr (by nlinarith [hbound])
    exact (show z+Delta ≤ c*S/(q.toReal+1) by
      simpa only [z, sub_add_cancel] using hscale).trans hbdiv
  nlinarith

end
end DiffusionLower.Dense
