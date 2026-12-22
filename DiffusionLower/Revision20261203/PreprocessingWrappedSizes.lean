import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! The integer sample sizes used by the wrapped A.17 construction:
rounding preserves exponential scale and separates the logarithmic
information windows. Uniform size mixing charges the one possible
exceptional size exactly once. -/

open Real Set
namespace DiffusionLower.Revision20261203
noncomputable section

def wrappedRoundedSize (base width : ℝ) {k : ℕ} (i : Fin k) : ℕ :=
  ⌈exp (base+5*width*(i:ℕ))⌉₊

theorem wrapped_ceil_log_mem {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈exp x⌉₊ ∧ x ≤ log (⌈exp x⌉₊:ℕ) ∧ log (⌈exp x⌉₊:ℕ) ≤ x+1 := by
  have hOne : 1 ≤ exp x := one_le_exp hx
  have hLo : exp x ≤ ((⌈exp x⌉₊:ℕ):ℝ) := Nat.le_ceil _
  have hpR : 0 < ((⌈exp x⌉₊:ℕ):ℝ) := (exp_pos _).trans_le hLo
  have hHi : ((⌈exp x⌉₊:ℕ):ℝ) ≤ exp (x+1) := by
    calc
      _ ≤ exp x+1 := (Nat.ceil_lt_add_one (exp_nonneg _)).le
      _ ≤ exp x+exp x := add_le_add_right hOne _
      _ = exp x*2 := by ring
      _ ≤ exp x*exp (1:ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1:ℝ)]) (exp_nonneg _)
      _ = _ := (exp_add _ _).symm
  exact ⟨Nat.cast_pos.1 hpR,by
    simpa only [log_exp] using log_le_log (exp_pos _) hLo, by
    simpa only [log_exp] using log_le_log hpR hHi⟩

theorem wrapped_rounded_log_size {base width : ℝ} (hb : 0 ≤ base) (hw : 0 ≤ width)
    {k : ℕ} (i : Fin k) :
    0 < wrappedRoundedSize base width i ∧
      base+5*width*(i:ℕ) ≤ log (wrappedRoundedSize base width i) ∧
      log (wrappedRoundedSize base width i) ≤ base+5*width*(i:ℕ)+1 := by
  unfold wrappedRoundedSize
  exact wrapped_ceil_log_mem (add_nonneg hb (by positivity))

theorem wrapped_rounded_separation {base width : ℝ} (hb : 0 ≤ base) (hw : 1 ≤ width)
    {k : ℕ} {i j : Fin k} (hij : i<j) :
    log (wrappedRoundedSize base width i)+4*width ≤ log (wrappedRoundedSize base width j) := by
  have hi := (wrapped_rounded_log_size hb (by linarith : 0≤width) i).2.2
  have hj := (wrapped_rounded_log_size hb (by linarith : 0≤width) j).2.1
  have hd : (i:ℕ)+1 ≤ (j:ℕ) := Nat.succ_le_of_lt hij
  have hdR : (i:ℕ)+(1:ℝ) ≤ (j:ℕ) := by exact_mod_cast hd
  have hMul := mul_le_mul_of_nonneg_left hdR (by linarith : 0 ≤ 5*width)
  linarith

theorem wrapped_rounded_information_window_unique {base width I : ℝ} (hb : 0 ≤ base) (hw : 1 ≤ width)
    {k : ℕ} {i j : Fin k}
    (hi : |log (wrappedRoundedSize base width i)-I| ≤ width)
    (hj : |log (wrappedRoundedSize base width j)-I| ≤ width) :
    i=j := by
  have hi := abs_le.1 hi
  have hj := abs_le.1 hj
  rcases lt_trichotomy i j with h | h | h
  · linarith [wrapped_rounded_separation hb hw h,hi.1,hj.2]
  · exact h
  · linarith [wrapped_rounded_separation hb hw h,hj.1,hi.2]

theorem wrapped_one_window_uniform_mean {base width I eta : ℝ} (hb : 0 ≤ base) (hw : 1 ≤ width)
    (he0 : 0 ≤ eta) {k : ℕ} (hk : 0 < k) (R : Fin k → ℝ)
    (hR : ∀ i, R i ≤ 1)
    (hAway : ∀ i, width < |log (wrappedRoundedSize base width i)-I| → R i ≤ eta) :
    (k:ℝ)⁻¹*∑ i, R i ≤ eta+1/(k:ℝ) := by
  classical
  let W : Finset (Fin k) := Finset.univ.filter (fun i => |log (wrappedRoundedSize base width i)-I|≤width)
  have hW : W.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    exact wrapped_rounded_information_window_unique hb hw
      (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  have hSum : ∑ i, R i ≤ (k:ℝ)*eta+1 := by
    calc
      _ ≤ ∑ i : Fin k, (eta+(if i∈W then (1:ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i∈W
        · simp only [hi,ite_true]
          linarith [hR i]
        · simp only [hi,ite_false,add_zero]
          exact hAway i (lt_of_not_ge (fun H => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _,H⟩)))
      _ = (k:ℝ)*eta+W.card := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← Finset.sum_filter]
        simp
      _ ≤ _ := add_le_add le_rfl (by exact_mod_cast hW)
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.2 hk
  exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hk'.le)).trans_eq (by field_simp)

end
end DiffusionLower.Revision20261203
