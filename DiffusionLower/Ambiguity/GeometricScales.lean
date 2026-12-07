import DiffusionLower.Ambiguity.Parameters
import Mathlib.Algebra.Field.GeomSum

/-!
# Numerical suppliers for the rare-pair energy estimates

These are numerical inequalities, rather than assertions about the actual
posterior score energy.  The latter additionally requires posterior averaging
and the within-pair/label decomposition in the score-cost track.
-/

open scoped BigOperators

namespace DiffusionLower.Ambiguity

noncomputable def geometricEnergyTerm (v : ℝ) : ℝ :=
  v * min 1 (4 * Real.exp (-v / 2))

 theorem geometricEnergyTerm_le_self {v : ℝ} (hv : 0 ≤ v) : geometricEnergyTerm v ≤ v := by
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hv).trans_eq (mul_one _)

 theorem geometricEnergyTerm_le_reciprocal {v : ℝ} (hv : 0 < v) :
    geometricEnergyTerm v ≤ 32 / v := by
  have he := Real.pow_div_factorial_le_exp (v / 2) (by positivity : 0 ≤ v / 2) 2
  norm_num at he
  have hm := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (Real.exp_pos (v / 2)).le)
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hm
  calc
    _ ≤ v * (4 * Real.exp (-v / 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le
    _ ≤ 32 / v := by
      rw [show -v / 2 = -(v / 2) by ring, Real.exp_neg]
      apply (le_div_iff₀ hv).mpr
      nlinarith

/-- A telescoping envelope avoids choosing a logarithmic crossing index. -/
noncomputable def geometricEnergyPotential (v : ℝ) : ℝ :=
  if v ≤ 1 then 64 - (4 / 3) * v else 128 / (3 * v)

 theorem geometricEnergyPotential_nonneg {v : ℝ} (hv : 0 < v) :
    0 ≤ geometricEnergyPotential v := by
  unfold geometricEnergyPotential
  split_ifs with h
  · linarith
  · positivity

 theorem geometricEnergyPotential_le {v : ℝ} (hv : 0 < v) :
    geometricEnergyPotential v ≤ 64 := by
  unfold geometricEnergyPotential
  split_ifs with h
  · linarith
  · have hd : (3 : ℝ) ≤ 3 * v := by linarith
    have hp := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 128) (by norm_num : (0 : ℝ) < 3) hd
    linarith

 theorem geometricEnergy_potential_step {v : ℝ} (hv : 0 < v) :
    geometricEnergyTerm v + geometricEnergyPotential (4 * v) ≤ geometricEnergyPotential v := by
  by_cases h : v ≤ 1
  · have ht := geometricEnergyTerm_le_self hv.le
    by_cases h4 : 4 * v ≤ 1
    · simp only [geometricEnergyPotential, h, h4, ite_true]
      linarith
    · simp only [geometricEnergyPotential, h, h4, ite_true, ite_false]
      have hd : (3 : ℝ) ≤ 3 * (4 * v) := by linarith
      have hp := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 128) (by norm_num : (0 : ℝ) < 3) hd
      linarith
  · have h4 : ¬4 * v ≤ 1 := by linarith
    simp only [geometricEnergyPotential, h, h4, ite_false]
    calc
      _ ≤ 32 / v + 128 / (3 * (4 * v)) := by linarith [geometricEnergyTerm_le_reciprocal hv]
      _ = _ := by field_simp; ring

/-- Every finite collection of geometric noise scales has uniformly bounded
within-pair numerical energy, independently of its starting scale. -/
 theorem geometric_energy_sum_le (v0 : ℝ) (hv0 : 0 < v0) (n : ℕ) :
    ∑ j : Fin n, geometricEnergyTerm (v0 * 4 ^ j.val) ≤ 64 := by
  have ht : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, geometricEnergyTerm (v0 * 4 ^ j)) +
        geometricEnergyPotential (v0 * 4 ^ n) ≤ geometricEnergyPotential v0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have heq : v0 * 4 ^ (n + 1) = 4 * (v0 * 4 ^ n) := by rw [pow_succ]; ring
      rw [heq]
      have hs := geometricEnergy_potential_step (by positivity : 0 < v0 * 4 ^ n)
      linarith
  have hp := geometricEnergyPotential_nonneg (by positivity : 0 < v0 * 4 ^ n)
  have hb := geometricEnergyPotential_le hv0
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => geometricEnergyTerm (v0 * 4 ^ j))]
  linarith [ht n]

 theorem pairRadius_sq {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) : pairRadius δ j ^ 2 = δ * 4 ^ j := by
  unfold pairRadius
  rw [mul_pow, Real.sq_sqrt hδ]
  congr 1
  rw [← pow_mul, mul_comm j 2, pow_mul]
  norm_num

 theorem sum_pairRadius_sq_le {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, pairRadius δ j.val ^ 2 ≤ (4 / 3) * largestRadius δ n ^ 2 := by
  simp_rw [pairRadius_sq hδ]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => δ * 4 ^ j), ← Finset.mul_sum]
  unfold largestRadius
  rw [pairRadius_sq hδ]
  have hgeom := geom_sum_mul (4 : ℝ) n
  have hp : (4 : ℝ) ^ n = 4 * 4 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  norm_num at hgeom
  rw [hp] at hgeom
  have hs : (∑ j ∈ Finset.range n, (4 : ℝ) ^ j) ≤ (4 / 3) * 4 ^ (n - 1) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs hδ]

 theorem sum_pairRadius_fourth_le {δ : ℝ} {n : ℕ} :
    ∑ j : Fin n, pairRadius δ j.val ^ 4 ≤
      largestRadius δ n ^ 2 * ∑ j : Fin n, pairRadius δ j.val ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := pairRadius_le_largest (δ := δ) j
  have hs : pairRadius δ j.val ^ 2 ≤ largestRadius δ n ^ 2 := by
    gcongr
    exact pairRadius_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (pairRadius δ j.val))]

 theorem scaled_fourth_exp_le {z : ℝ} (hz : 0 ≤ z) :
    z ^ 4 * Real.exp (-z / 64) ≤ 24 * (64 : ℝ) ^ 4 := by
  have he := Real.pow_div_factorial_le_exp (z / 64) (by positivity : 0 ≤ z / 64) 4
  norm_num at he
  have hm := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (Real.exp_pos (z / 64)).le)
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hm
  rw [show -z / 64 = -(z / 64) by ring, Real.exp_neg]
  nlinarith

/-- Numerical small-noise label supplier, retaining the rare mass and 1/n.
The score-energy proof must additionally establish its actual decoder bound. -/
 theorem small_label_energy_numerical {n : ℕ} {β z : ℝ} (hn : 0 < n)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 64 * n * logFactor β ≤ z) :
    (n : ℝ) ^ 2 * z * Real.exp (-z / 32) ≤ (24 * (64 : ℝ) ^ 4) * β / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := logFactor_ge_one hβ hβ1
  have hL0 : 0 ≤ logFactor β := by linarith
  have hnl : logFactor β ≤ n * logFactor β := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hL0]
  have hz0 : 0 ≤ z := by nlinarith
  have hnz : (n : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_left hL hnR.le
    nlinarith
  have hexp : Real.exp (-z / 64) ≤ β := by
    have hl : -z / 64 ≤ Real.log β := by
      unfold logFactor at hnl hz hL
      rw [one_div, Real.log_inv] at hnl hz hL
      nlinarith
    exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hβ)
  have hratio : (n : ℝ) ^ 2 * z ≤ z ^ 4 / n := by
    apply (le_div_iff₀ hnR).mpr
    have hp : (n : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hnR.le hnz 3
    nlinarith [mul_le_mul_of_nonneg_right hp hz0]
  calc
    _ = ((n : ℝ) ^ 2 * z) * Real.exp (-z / 64) * Real.exp (-z / 64) := by
      rw [show Real.exp (-z / 32) = Real.exp (-z / 64) * Real.exp (-z / 64) by
        rw [← Real.exp_add]
        congr 1
        ring]
      ring
    _ ≤ (z ^ 4 / n) * β * Real.exp (-z / 64) := by gcongr
    _ = β / n * (z ^ 4 * Real.exp (-z / 64)) := by ring
    _ ≤ β / n * (24 * (64 : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (scaled_fourth_exp_le hz0) (by positivity)
    _ = _ := by ring

/-- The source small-noise regime implies the numerical label threshold. -/
 theorem small_noise_z_lower_bound {n : ℕ} {A δ β t : ℝ} (hn : 0 < n)
    (hA : 128 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (htM : t ≤ atomBound A n δ β * largestRadius δ n) :
    64 * n * logFactor β ≤ centerSpacing A n δ β ^ 2 / t := by
  have hL : 0 ≤ logFactor β := (by norm_num : (0 : ℝ) ≤ 1).trans (logFactor_ge_one hβ hβ1)
  have hLpos : 0 < logFactor β := lt_of_lt_of_le zero_lt_one (logFactor_ge_one hβ hβ1)
  have hApos : 0 < A := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < largestRadius δ n := pairRadius_pos hδ (n - 1)
  have hR : 0 < centerSpacing A n δ β := by unfold centerSpacing; positivity
  apply (le_div_iff₀ ht).mpr
  have htime := mul_le_mul_of_nonneg_left htM (by positivity : 0 ≤ 64 * (n : ℝ) * logFactor β)
  have hconst := mul_le_mul_of_nonneg_right hA
    (by positivity : 0 ≤ (n : ℝ)^2 * largestRadius δ n * logFactor β * centerSpacing A n δ β)
  unfold atomBound at htime
  have heq : A * ((n : ℝ)^2 * largestRadius δ n * logFactor β * centerSpacing A n δ β) =
      centerSpacing A n δ β ^ 2 := by unfold centerSpacing; ring
  rw [heq] at hconst
  nlinarith

/-- The large-noise regime lies beyond every pair's squared radius. -/
 theorem large_noise_radius_sq_le {n : ℕ} {A δ β t : ℝ} (hn : 0 < n)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (htM : atomBound A n δ β * largestRadius δ n ≤ t) :
    largestRadius δ n ^ 2 ≤ t := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ largestRadius δ n := pairRadius_nonneg _ _
  have hR := spacing_ge_radius (δ := δ) hA hn hβ hβ1
  have hM : largestRadius δ n ≤ atomBound A n δ β := by unfold atomBound; nlinarith
  exact (by nlinarith [mul_le_mul_of_nonneg_right hM hr] : largestRadius δ n ^ 2 ≤ atomBound A n δ β * largestRadius δ n).trans htM

end DiffusionLower.Ambiguity
