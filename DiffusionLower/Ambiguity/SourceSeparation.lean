import DiffusionLower.Ambiguity.Geometry
import DiffusionLower.Ambiguity.TerminalExperiment

/-!
# Terminal separation at the original source parameters

The rare-pair spacing and radii are exactly those of `con:rare-pairs`.
All decoder separation, background-tail and probability obligations are
proved from the original parameters; no score-cost or admissibility
certificate is assumed here.
-/

open MeasureTheory

namespace DiffusionLower.Ambiguity

/-- The source spacing dominates four Gaussian standard deviations times
its actual logarithmic factor. -/
theorem source_spacing_ge_four_sqrt_log {n : ℕ} {A δ β : ℝ}
    (hn : 0 < n) (hA : 4 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    4 * Real.sqrt δ * logFactor β ≤ centerSpacing A n δ β := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hr : Real.sqrt δ ≤ largestRadius δ n := sqrt_le_pairRadius (n - 1)
  have hc : 4 ≤ A * (n : ℝ) ^ 2 := by nlinarith
  have hp : 4 * Real.sqrt δ ≤ A * (n : ℝ) ^ 2 * largestRadius δ n :=
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg δ)).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
  exact mul_le_mul_of_nonneg_right hp (by linarith [logFactor_ge_one hβ hβ1])

/-- The actual background decoder tail is at most beta, already for A>=4. -/
theorem source_background_tail_le {n : ℕ} {A δ β : ℝ}
    (hn : 0 < n) (hA : 4 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Real.exp (-(((centerSpacing A n δ β / 4) / Real.sqrt δ) ^ 2) / 2) ≤ β := by
  have hs := source_spacing_ge_four_sqrt_log hn hA hβ hβ1 (δ := δ)
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hL := logFactor_ge_one hβ hβ1
  have hdiv : logFactor β ≤ (centerSpacing A n δ β / 4) / Real.sqrt δ := by
    apply (le_div_iff₀ hσ).2
    nlinarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ logFactor β) hdiv 2
  have hLeq : logFactor β = 1 - Real.log β := by
    simp [logFactor, sub_eq_add_neg]
  calc
    _ ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr (by
      rw [hLeq] at hsq
      nlinarith [sq_nonneg (Real.log β)])
    _ = β := Real.exp_log hβ

/-- Every rare atom is to the right of the background's R/4 decoder threshold. -/
theorem source_rare_atom_right {n : ℕ} {A δ β : ℝ}
    (hn : 0 < n) (hA : 4 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (i : Atom n) (hi : i ≠ none) :
    centerSpacing A n δ β / 2 ≤
      scalarLocation (centerSpacing A n δ β) (fun j => pairRadius δ j.val) i := by
  cases i with
  | none => exact False.elim (hi rfl)
  | some p =>
    rcases p with ⟨j, s⟩
    have hr : 0 ≤ largestRadius δ n := pairRadius_nonneg _ _
    have hR : 4 * largestRadius δ n ≤ centerSpacing A n δ β :=
      (mul_le_mul_of_nonneg_right hA hr).trans
        (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
    have hs := (signed_radius_bounds (fun j : Fin n => pairRadius δ j.val)
      (Real.sqrt_nonneg δ) (fun j => sqrt_le_pairRadius j.val) pairRadius_le_largest j s).1
    have hR0 : 0 ≤ centerSpacing A n δ β := by linarith
    have hj := mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hR0
    change centerSpacing A n δ β / 2 ≤
      ((j.val : ℝ) + 1) * centerSpacing A n δ β + sign s * pairRadius δ j.val
    nlinarith

/-- The actual source rare-pair targets have terminal Hellinger separation,
with all source geometric and tail obligations discharged. -/
theorem source_rare_target_hellinger {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {A β α δ : ℝ}
    (hA : 4 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α)
    (hα : |α| ≤ 1) (hδ : 0 < δ) :
    let R := centerSpacing A n δ β
    let radii : Fin n → ℝ := fun j => pairRadius δ j.val
    α ^ 2 * β / 32 ≤ @SqrtDiffusion.squaredHellinger (Euc d) _
      (smoothed (prior hd R radii β α) δ) (smoothed (prior hd R radii β (-α)) δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ) := by
  let : LinearOrder (Atom n) := atomLinearOrder n
  intro R radii
  have hRpos : 0 < R := lt_of_lt_of_le
    (mul_pos (by linarith : 0 < A) (pairRadius_pos hδ (n - 1)))
    (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  apply actual_rare_target_hellinger hd hn R radii hβ hβ1 hα0 hα hδ
    (b := R / 4) (by positivity)
  · intro i j hji
    simp only [location_first_coordinate]
    exact rare_scalarLocation_separated hn hA hβ hβ1 j i hji
  · intro j hj
    rw [location_first_coordinate]
    have h := source_rare_atom_right hn hA hβ hβ1 j hj (δ := δ)
    change 2 * (R / 4) ≤ scalarLocation R radii j
    linarith
  · exact source_background_tail_le hn hA hδ hβ hβ1

/-- The same source priors have terminal TV separation linear in alpha. -/
theorem source_rare_target_tv {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {A β α δ : ℝ}
    (hA : 4 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α)
    (hα : |α| ≤ 1) (hδ : 0 < δ) :
    let R := centerSpacing A n δ β
    let radii : Fin n → ℝ := fun j => pairRadius δ j.val
    α * β / 4 ≤ @SqrtDiffusion.totalVariationDistance (Euc d) _
      (smoothed (prior hd R radii β α) δ) (smoothed (prior hd R radii β (-α)) δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ) := by
  let : LinearOrder (Atom n) := atomLinearOrder n
  intro R radii
  apply actual_rare_target_tv hd hn R radii hβ hβ1 hα0 hα hδ
  intro i j hji
  simp only [location_first_coordinate]
  exact rare_scalarLocation_separated hn hA hβ hβ1 j i hji

end DiffusionLower.Ambiguity
