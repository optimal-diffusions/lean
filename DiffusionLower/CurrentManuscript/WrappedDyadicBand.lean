import DiffusionLower.CurrentManuscript.WrappedCompactRetained
import Mathlib.Order.Interval.Finset.Nat

/-! Literal candidate sizes 2^j throughout the printed logarithmic band. -/

noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript

def currentWrappedDyadicBand (base : ℝ) : Finset ℕ :=
  Finset.Icc ⌈base/log 2⌉₊ ⌊2*base/log 2⌋₊

theorem currentWrappedDyadicBand_subset (base : ℝ) :
    currentWrappedDyadicBand base⊆Finset.range (⌊2*base/log 2⌋₊+1) := by
  intro j hj
  have h := (Finset.mem_Icc.mp hj).2
  exact Finset.mem_range.mpr (by omega)

theorem currentWrappedDyadicBand_card {base : ℝ} (hbase : 2*log 2≤base) :
    base/(2*log 2)≤((currentWrappedDyadicBand base).card:ℝ) := by
  have hlog : 0<log 2 := log_pos (by norm_num)
  have ha : 2≤base/log 2 := (le_div_iff₀ hlog).mpr (by simpa only [mul_comm] using hbase)
  have ha0 : 0≤base/log 2 := by linarith
  have hc := Nat.ceil_lt_add_one ha0
  have hl : ⌈base/log 2⌉₊≤⌊2*base/log 2⌋₊ := by
    apply Nat.le_floor
    rw [show 2*base/log 2=2*(base/log 2) by ring]
    linarith
  rw [currentWrappedDyadicBand,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have hf := Nat.lt_floor_add_one (2*base/log 2)
  rw [show base/(2*log 2)=(base/log 2)/2 by ring]
  rw [show 2*base/log 2=2*(base/log 2) by ring] at hf ⊢
  nlinarith

theorem currentWrappedDyadicBand_size {base : ℝ} (hbase : 0≤base) {j : ℕ}
    (hj : j∈currentWrappedDyadicBand base) :
    exp base≤((2:ℕ)^j:ℝ) ∧ ((2:ℕ)^j:ℝ)≤exp (2*base) := by
  have hlog : 0<log 2 := log_pos (by norm_num)
  have hn : 0<((2:ℕ)^j:ℝ) := by positivity
  have hLo := (Nat.le_ceil (base/log 2)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
  have hHi := (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (show 0≤2*base/log 2 by positivity))
  have hlogn : log (((2:ℕ)^j):ℝ)=(j:ℝ)*log 2 := by
    norm_num only [Nat.cast_ofNat]
    rw [log_pow]
  constructor
  · apply (log_le_log_iff (exp_pos _) hn).mp
    rw [log_exp,hlogn]
    exact (div_le_iff₀ hlog).mp hLo
  · apply (log_le_log_iff hn (exp_pos _)).mp
    rw [hlogn,log_exp]
    exact (le_div_iff₀ hlog).mp hHi

end DiffusionLower.CurrentManuscript
