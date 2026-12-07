import DiffusionLower.Dense.RevisedConstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact size geometry of the revised dense book

The floor M is distinguished from the ambient d. The lower bound on M and
the upper bound on all words are quantified with explicit finite thresholds.
-/

open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

theorem cloudCount_upper {κ : ℝ} (hκ : 0 ≤ κ) (d : ℕ) :
    (cloudCount κ d : ℝ) ≤ κ*(d:ℝ)/(4*Real.log 2) := by
  apply Nat.floor_le
  positivity

theorem cloudCount_lower {κ : ℝ} (_hκ : 0 < κ) {d : ℕ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    κ*(d:ℝ)/(8*Real.log 2) ≤ (cloudCount κ d : ℝ) := by
  let x := κ*(d:ℝ)/(4*Real.log 2)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 2 ≤ x := by
    change 2 ≤ κ*(d:ℝ)/(4*Real.log 2)
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have h := Nat.lt_floor_add_one x
  change x < (cloudCount κ d : ℝ)+1 at h
  have hid : κ*(d:ℝ)/(8*Real.log 2) = x/2 := by dsimp [x]; ring
  rw [hid]
  linarith

theorem cloudCount_pos {κ : ℝ} (hκ : 0 < κ) {d : ℕ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    1 ≤ cloudCount κ d := by
  have hh := cloudCount_lower hκ hd
  have hden : 0 < 8*Real.log 2 := by positivity
  have h1 := (le_div_iff₀ hden).2 (show 1*(8*Real.log 2) ≤ κ*(d:ℝ) by simpa only [one_mul] using hd)
  exact_mod_cast h1.trans hh

theorem dim_div_cloudCount_le {κ : ℝ} (hκ : 0 < κ) {d : ℕ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    (d:ℝ)/(cloudCount κ d : ℝ) ≤ 8*Real.log 2/κ := by
  have hM : (0:ℝ) < cloudCount κ d := by
    exact_mod_cast (show 0 < cloudCount κ d from cloudCount_pos hκ hd)
  apply (div_le_iff₀ hM).2
  have hh := cloudCount_lower hκ hd
  have hden : 0 < 8*Real.log 2 := by positivity
  have hh' := (div_le_iff₀ hden).1 hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hκ).2
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh' 

theorem wordIndex_card_lt (M : ℕ) :
    Fintype.card (WordIndex M) < 2*4^M := by
  rw [show Fintype.card (WordIndex M) =
      ∑ i : Fin M, DiffusionLower.Dense.cloudSize M i by
        simp only [Fintype.card_sigma, Fintype.card_fin]]
  rw [Fin.sum_univ_eq_sum_range (DiffusionLower.Dense.cloudSize M)]
  exact DiffusionLower.Dense.sum_cloudSize_lt M

theorem wordIndex_card_le_exp {κ : ℝ} (hκ : 0 < κ) {d : ℕ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    (Fintype.card (WordIndex (cloudCount κ d)) : ℝ) ≤ Real.exp (κ*(d:ℝ)) := by
  let M := cloudCount κ d
  have hcard : (Fintype.card (WordIndex M) : ℝ) ≤ 2*(4:ℝ)^M := by
    exact_mod_cast (wordIndex_card_lt M).le
  have hlog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hM := (le_div_iff₀ (by positivity : 0 < 4*Real.log 2)).1 (show
    (cloudCount κ d : ℝ) ≤ κ*(d:ℝ)/(4*Real.log 2) from cloudCount_upper hκ.le d)
  refine hcard.trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),
    ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_add, hlog]
  apply Real.exp_le_exp.2
  have hh : (M:ℝ)*(4*Real.log 2) ≤ κ*(d:ℝ) := hM
  have hnon : 0 ≤ κ*(d:ℝ) := by positivity
  nlinarith only [hh,hd,hnon]

theorem minimum_mass_le_exp {κ : ℝ} (hκ : 0 < κ) {d : ℕ}
    (hd : 8*Real.log 2 ≤ κ*(d:ℝ)) :
    (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ Real.exp (-(κ*(d:ℝ))/32) := by
  have hM := cloudCount_lower hκ hd
  have hh := (div_le_iff₀ (by positivity : 0 < 8*Real.log 2)).1 hM
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.2
  linarith [mul_comm (cloudCount κ d:ℝ) (8*Real.log 2)]

end
end DiffusionLower.Dense.Revised
