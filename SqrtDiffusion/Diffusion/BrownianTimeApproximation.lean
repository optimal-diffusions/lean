import SqrtDiffusion.Diffusion.BrownianDyadicGrid
import Mathlib.Algebra.Order.Floor.Ring

/-! # Actual dyadic approximants to every unit-interval time, including endpoints -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open Filter Set
open scoped Topology

def dyadicIndex (m : ℕ) (t : Icc (0:ℝ) 1) : Fin (2^m+1) :=
  ⟨⌊(2:ℝ)^m*t.val⌋₊,by
    have h : ⌊(2:ℝ)^m*t.val⌋₊ ≤ 2^m := by
      apply Nat.floor_le_of_le
      norm_cast
      nlinarith [t.property.2,pow_pos (by norm_num : (0:ℝ)<2) m]
    omega⟩

def dyadicTime (m : ℕ) (t : Icc (0:ℝ) 1) : Icc (0:ℝ) 1 := gridTime m (dyadicIndex m t)

theorem dyadicTime_le (m : ℕ) (t : Icc (0:ℝ) 1) : (dyadicTime m t).val ≤ t.val := by
  change (⌊(2:ℝ)^m*t.val⌋₊:ℝ)/(2:ℝ)^m ≤ t.val
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (⌊(2:ℝ)^m*t.val⌋₊:ℝ) ≤ (2:ℝ)^m*t.val :=
    Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) m) t.property.1)
  linarith

theorem dyadicTime_lower (m : ℕ) (t : Icc (0:ℝ) 1) :
    t.val-(1/2:ℝ)^m ≤ (dyadicTime m t).val := by
  change t.val-(1/2:ℝ)^m ≤ (⌊(2:ℝ)^m*t.val⌋₊:ℝ)/(2:ℝ)^m
  rw [div_pow,one_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  have h := Nat.lt_floor_add_one ((2:ℝ)^m*t.val)
  have hp : (2:ℝ)^m ≠ 0 := by positivity
  rw [sub_mul,div_mul_cancel₀ _ hp]
  nlinarith

theorem tendsto_dyadicTime_val (t : Icc (0:ℝ) 1) :
    Tendsto (fun m => (dyadicTime m t).val) atTop (𝓝 t.val) := by
  have h : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h' : Tendsto (fun m : ℕ => t.val-(1/2:ℝ)^m) atTop (𝓝 t.val) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
    (fun m => dyadicTime_lower m t) (fun m => dyadicTime_le m t)

theorem tendsto_dyadicTime (t : Icc (0:ℝ) 1) :
    Tendsto (fun m => dyadicTime m t) atTop (𝓝 t) :=
  tendsto_subtype_rng.mpr (tendsto_dyadicTime_val t)

end SqrtDiffusion.Diffusion.Brownian
