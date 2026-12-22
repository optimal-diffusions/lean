import DiffusionLower.Main.RevisedRemainder

/-! Remove the old exponential remainder using the new score-accuracy
condition, uniformly down to arbitrarily small accuracy. -/

open Real DiffusionLower.RevisedPadding

namespace DiffusionLower.Revision20261203

theorem ambient_log_dominates_previous {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    paperAccuracyLog d δ ε ≤ log (d/(δ*ε)) := by
  unfold paperAccuracyLog
  have hsd : δ ≤ sqrt δ := by
    have hS : sqrt δ ≤ 1 := by simpa using sqrt_le_sqrt hδ1
    calc
      δ = sqrt δ*sqrt δ := (mul_self_sqrt hδ.le).symm
      _ ≤ sqrt δ*1 := mul_le_mul_of_nonneg_left hS (sqrt_nonneg δ)
      _ = _ := mul_one _
  apply log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity)
    (mul_le_mul_of_nonneg_right hsd hε.le)

theorem intrinsic_mass_remove_full_accuracy {d : ℕ} (hd : 1 ≤ d) {δ ε D esc K : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (hD : 0 < D) (hK : 0 < K)
    (hScore : esc^2 ≤ K*ε^2/min D (log (d/(δ*ε)))) :
    D*esc^2/ε^2 ≤ max 2 (K*max 1 (6/Dense.Revised.tailRate))*
      max 1 (massTerm D esc ε) := by
  let L := log (d/(δ*ε))
  let F := max 1 (6/Dense.Revised.tailRate)
  have hF : 1 ≤ F := le_max_left _ _
  have hF0 : 0 ≤ F := by linarith
  have hE2 : 0 < ε^2 := sq_pos_of_pos hε
  have hLold : 0 < paperAccuracyLog d δ ε := by
    have hh : 1 < (1/ε) := (lt_div_iff₀ hε).2 (by linarith)
    have hOld : log (1/ε) ≤ paperAccuracyLog d δ ε := by
      simpa only [one_div] using log_inv_eps_le_accuracyLog hd hδ hδ1 hε
    exact (log_pos hh).trans_le hOld
  have hL : 0 < L := hLold.trans_le (ambient_log_dominates_previous hd hδ hδ1 hε)
  have hScoreProd : esc^2*min D L ≤ K*ε^2 :=
    (le_div_iff₀ (lt_min hD hL)).1 hScore
  by_cases hs : intrinsicTail D ≤ ε^2
  · have hDen0 := add_pos hE2 (intrinsicTail_pos D)
    have hDen : ε^2+intrinsicTail D ≤ 2*ε^2 := by linarith
    have hDom : D*esc^2/ε^2 ≤ 2*massTerm D esc ε := by
      unfold massTerm
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hE2 hDen0).2
      nlinarith [mul_le_mul_of_nonneg_left hDen (mul_nonneg hD.le (sq_nonneg esc))]
    exact hDom.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (div_nonneg (mul_nonneg hD.le (sq_nonneg _)) hDen0.le)
      ((show (0:ℝ) ≤ 2 by norm_num).trans (le_max_left _ _)))
  · have hDold := dimension_le_log_of_small hd hδ hδ1 hε hε1 (le_of_not_ge hs)
    have hDlog : D ≤ F*L := hDold.trans (mul_le_mul (le_max_right _ _)
      (ambient_log_dominates_previous hd hδ hδ1 hε)
      hLold.le hF0)
    have hDmin : D ≤ F*min D L := by
      rw [mul_min_of_nonneg _ _ hF0]
      exact le_min (by simpa using mul_le_mul_of_nonneg_right hF hD.le) hDlog
    have hU : D*esc^2/ε^2 ≤ K*F := by
      apply (div_le_iff₀ hE2).2
      calc
        _ ≤ (F*min D L)*esc^2 := mul_le_mul_of_nonneg_right hDmin (sq_nonneg _)
        _ = F*(esc^2*min D L) := by ring
        _ ≤ F*(K*ε^2) := mul_le_mul_of_nonneg_left hScoreProd hF0
        _ = _ := by ring
    refine hU.trans ?_
    have h1 : 1 ≤ max 1 (massTerm D esc ε) := le_max_left _ _
    have h0 : 0 ≤ K*F := mul_nonneg hK.le hF0
    simpa only [mul_one] using mul_le_mul (le_max_right (2:ℝ) (K*F)) h1 zero_le_one
      ((show (0:ℝ) ≤ 2 by norm_num).trans (le_max_left _ _))

end DiffusionLower.Revision20261203
