import DiffusionLower.Dense.Calibration
import DiffusionLower.Dense.Transfer
import DiffusionLower.Reduction.FirstQuery

/-!
# Accuracy-dependent dense query lower bounds and KL risk profile

Source: `thm:accuracy-dependent` and `prop:kl-profile`. Named absolute
constants are fixed by the actual dense construction. Every final theorem
uses the actual admissible-family transfer, with arbitrary private randomness,
adaptive score evaluations and the existing almost-sure termination promise.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace DiffusionLower.Dense
noncomputable section

/-- Numeric joining step only. Actual theorems below discharge the transfer
implication using the constructed admissible family, separately in each KL
orientation. The count is never assumed finite. -/
private theorem count_of_calibrated_transfer {D esc eps : ℝ} {q r : ℝ≥0∞}
    (hD : dimensionThreshold ≤ D) (heps0 : 0 ≤ eps) (heps : eps ≤ accuracyCutoff)
    (hfirst : ENNReal.ofReal (1/8) ≤ q) (hrisk : r ≤ ENNReal.ofReal (eps^2))
    (htransfer : 1 ≤ calibratedK D esc eps →
      q ≤ ENNReal.ofReal (calibratedMass D eps*calibratedK D esc eps/24) →
      ENNReal.ofReal (calibratedMass D eps/16) ≤ r) :
    ENNReal.ofReal (queryConstant*max 1 (D*esc^2/(eps^2+remainder D))) ≤ q := by
  have hbetaPos := calibratedMass_pos D eps
  apply calibrated_max_count hfirst
  by_cases hK : 1 ≤ calibratedK D esc eps
  · have hdense : ENNReal.ofReal (calibratedMass D eps*calibratedK D esc eps/24) ≤ q := by
      apply le_of_lt
      apply lt_of_not_ge
      intro hsmall
      have h := (htransfer hK hsmall).trans hrisk
      exact (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < calibratedMass D eps/16)).mpr
        (calibrated_separation D eps))) h
    apply le_trans ?_ hdense
    apply ENNReal.ofReal_le_ofReal
    rw [calibrated_count_identity]
    exact mul_le_mul_of_nonneg_right queryConstant_le_dense
      (div_nonneg (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc))
        (calibratedEnergy_pos D eps).le)
  · exact (ENNReal.ofReal_le_ofReal
      (calibrated_small_K hD (lt_of_not_ge hK) (calibratedMass_le_quarter hD heps0 heps))).trans hfirst


variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The forward-KL form of the actual accuracy-dependent query lower bound.
The conclusion holds for every nonnegative advertised score tolerance. -/
theorem forward_query_lower_bound
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (_hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    ENNReal.ofReal (queryConstant*max 1 (D*esc^2/(eps^2+remainder D))) ≤
      uniformCount A μ D δ esc := by
  have hd : 2 ≤ d := by exact_mod_cast dimensionThreshold_ge_two.trans (hD.trans hDd)
  have hD1 : 1 ≤ D := by linarith [dimensionThreshold_ge_two]
  have hfirst := first_query_forwardKL A μ hd hD1 hδ hδ1 hterm hrisk heps.le
    (heps'.trans accuracyCutoff_le_firstQuery)
  apply count_of_calibrated_transfer hD heps.le heps' hfirst hrisk
  intro hK hcount
  have hb := calibratedMass_le_quarter hD heps.le heps'
  have hr := remainder_le_calibratedMass_div D eps
  have hp := calibratedMass_pos D eps
  exact (dense_uniform_kl_lower_bounds A μ hD hDd hδ hδ1
    (mass_cutoff_le_calibratedMass hD eps) (by linarith) hK (by rw [calibratedK_score hD])
    (by linarith) (calibrated_transfer_bound hK hcount) hterm).1

/-- The reverse-KL orientation has exactly the same absolute constants and
requires only its own uniform-risk assumption. -/
theorem reverse_query_lower_bound
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (_hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    ENNReal.ofReal (queryConstant*max 1 (D*esc^2/(eps^2+remainder D))) ≤
      uniformCount A μ D δ esc := by
  have hd : 2 ≤ d := by exact_mod_cast dimensionThreshold_ge_two.trans (hD.trans hDd)
  have hD1 : 1 ≤ D := by linarith [dimensionThreshold_ge_two]
  have hfirst := first_query_reverseKL A μ hd hD1 hδ hδ1 hterm hrisk heps.le
    (heps'.trans accuracyCutoff_le_firstQuery)
  apply count_of_calibrated_transfer hD heps.le heps' hfirst hrisk
  intro hK hcount
  have hb := calibratedMass_le_quarter hD heps.le heps'
  have hr := remainder_le_calibratedMass_div D eps
  have hp := calibratedMass_pos D eps
  exact (dense_uniform_kl_lower_bounds A μ hD hDd hδ hδ1
    (mass_cutoff_le_calibratedMass hD eps) (by linarith) hK (by rw [calibratedK_score hD])
    (by linarith) (calibrated_transfer_bound hK hcount) hterm).2

/-- Source corollary when the retained exponential remainder is below eps². -/
theorem forward_query_lower_bound_of_remainder_le
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hrem : remainder D ≤ eps^2) (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    ENNReal.ofReal ((queryConstant/2)*max 1 (D*esc^2/eps^2)) ≤
      uniformCount A μ D δ esc := by
  apply le_trans (ENNReal.ofReal_le_ofReal (count_without_remainder
    (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc)) heps
    (remainder_pos D) hrem queryConstant_pos.le))
  exact forward_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk

theorem reverse_query_lower_bound_of_remainder_le
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hrem : remainder D ≤ eps^2) (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    ENNReal.ofReal ((queryConstant/2)*max 1 (D*esc^2/eps^2)) ≤
      uniformCount A μ D δ esc := by
  apply le_trans (ENNReal.ofReal_le_ofReal (count_without_remainder
    (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc)) heps
    (remainder_pos D) hrem queryConstant_pos.le))
  exact reverse_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk

/-- Actual forward KL risk profile at finite expected query count. The risk
itself may be zero or infinite. -/
theorem forward_risk_profile
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (hterm : TerminatesAS A μ D δ esc) (hq : uniformCount A μ D δ esc ≠ ∞) :
    ENNReal.ofReal (riskConstant*min 1 (D*esc^2/((uniformCount A μ D δ esc).toReal+1))
      -remainder D) ≤ uniformForwardKL A μ D δ esc := by
  apply risk_lower_of_accuracy_count hq
    (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc))
    (remainder_pos D) queryConstant_pos.le accuracyCutoff_pos riskConstant_pos.le
    riskConstant_le_query riskConstant_le_accuracy_sq
  intro eps heps heps' hrisk
  apply le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right 1 (D*esc^2/(eps^2+remainder D))) queryConstant_pos.le))
  exact forward_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk

/-- Actual reverse KL risk profile; no assumption on the forward risk. -/
theorem reverse_risk_profile
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (hterm : TerminatesAS A μ D δ esc) (hq : uniformCount A μ D δ esc ≠ ∞) :
    ENNReal.ofReal (riskConstant*min 1 (D*esc^2/((uniformCount A μ D δ esc).toReal+1))
      -remainder D) ≤ uniformReverseKL A μ D δ esc := by
  apply risk_lower_of_accuracy_count hq
    (mul_nonneg (dimension_pos_of_threshold hD).le (sq_nonneg esc))
    (remainder_pos D) queryConstant_pos.le accuracyCutoff_pos riskConstant_pos.le
    riskConstant_le_query riskConstant_le_accuracy_sq
  intro eps heps heps' hrisk
  apply le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right 1 (D*esc^2/(eps^2+remainder D))) queryConstant_pos.le))
  exact reverse_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk


/-- Source-facing existential package. One fixed choice of absolute constants
works simultaneously for every ambient dimension, every probability seed
space, every adaptive algorithm, and either KL orientation. -/
theorem accuracy_dependent :
    ∃ d0 cQuery cTail CTail esc0 eps0 : ℝ,
      2 ≤ d0 ∧ 0 < cQuery ∧ 0 < cTail ∧ 0 < CTail ∧ 0 < esc0 ∧
      0 < eps0 ∧ eps0 ≤ 1/16 ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), d0 ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 ≤ esc → esc ≤ esc0 → 0 < eps → eps ≤ eps0 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (Query d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ], TerminatesAS A μ D δ esc →
          (uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps^2) →
            ENNReal.ofReal (cQuery*max 1 (D*esc^2/(eps^2+CTail*Real.exp (-cTail*D)))) ≤
              uniformCount A μ D δ esc) ∧
          (uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps^2) →
            ENNReal.ofReal (cQuery*max 1 (D*esc^2/(eps^2+CTail*Real.exp (-cTail*D)))) ≤
              uniformCount A μ D δ esc) := by
  refine ⟨dimensionThreshold, queryConstant, remainderRate, 4, 1, accuracyCutoff,
    dimensionThreshold_ge_two, queryConstant_pos, remainderRate_pos, by norm_num,
    by norm_num, accuracyCutoff_pos, accuracyCutoff_le_firstQuery, ?_⟩
  intro d D δ esc eps hD hDd hδ hδ1 hesc _ heps heps' Ω _ A μ _ hterm
  constructor
  · intro hrisk
    exact forward_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk
  · intro hrisk
    exact reverse_query_lower_bound A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk

end
end DiffusionLower.Dense
