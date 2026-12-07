import SqrtDiffusion.Algorithm.NovemberGridGaussianSelector

/-! Aligned candidate and capacity lengths. The total score multiplier
comes from summing aligned lengths, not from the number of fine sites
times the longest length. -/

open Finset
open SqrtDiffusion.NovemberGridPadding
noncomputable section

namespace SqrtDiffusion.Algorithm.UniformDyadicSelector

local instance (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

def candidateWeight {N J : ℕ} (hf : ℝ) (s : Site N) (j : Level J) : ℝ :=
  if Allowed N J s.val j.val then step hf j.val else 0

def availableWeight {N : ℕ} (J : ℕ) (hf : ℝ) (s : Site N) : ℝ :=
  if hs : s.val < N then step hf (capacity J s.val hs) else 0

private theorem step_nonneg_of_fine {hf : ℝ} (h : 0 ≤ hf) (j : ℕ) : 0 ≤ step hf j := by
  unfold step; positivity

theorem candidateWeight_nonneg {N J : ℕ} {hf : ℝ} (hhf : 0 ≤ hf) (s : Site N) (j : Level J) :
    0 ≤ candidateWeight hf s j := by
  unfold candidateWeight
  split
  · exact step_nonneg_of_fine hhf _
  · rfl

theorem availableWeight_nonneg {N : ℕ} (J : ℕ) {hf : ℝ} (hhf : 0 ≤ hf) (s : Site N) :
    0 ≤ availableWeight J hf s := by
  unfold availableWeight
  split
  · exact step_nonneg_of_fine hhf _
  · rfl

private theorem sum_range_step_add_fine (hf : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, step hf j)+hf = step hf m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,step_succ]
    linarith only [ih]

/-- Every aligned length at the site sums to at most twice its capacity. -/
theorem sum_candidateWeight_le_twice_available {N J : ℕ} {hf : ℝ} (hhf : 0 ≤ hf)
    (s : Site N) : (∑ j : Level J, candidateWeight hf s j) ≤ 2*availableWeight J hf s := by
  classical
  by_cases hs : s.val < N
  · let m := capacity J s.val hs
    let f : ℕ → ℝ := fun j => if Allowed N J s.val j then step hf j else 0
    have hFil : (Finset.range (J+1)).filter (Allowed N J s.val) = Finset.range (m+1) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      constructor
      · intro h
        exact Nat.lt_succ_of_le (le_capacity hs h.2)
      · intro h
        exact ⟨Nat.lt_succ_of_le ((Nat.le_of_lt_succ h).trans (capacity_mem hs).1),
          (allowed_iff_le_capacity hs).2 (Nat.le_of_lt_succ h)⟩
    change (∑ j : Fin (J+1), f j.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range]
    unfold f
    rw [← Finset.sum_filter, hFil]
    change _ ≤ 2*(if hi : s.val < N then step hf (capacity J s.val hi) else 0)
    rw [dite_eq_left hs]
    have hh := sum_range_step_add_fine hf (m+1)
    rw [step_succ] at hh
    linarith only [hh,hhf]
  · have ht : ∀ j, ¬ Allowed N J s.val j := by
      intro j h
      have hp := cells_pos j
      have hEnd := h.2.2
      exact hs (by omega)
    simp [candidateWeight,availableWeight,hs,ht]

/-- Starts of one fixed dyadic length inject into the complete blocks of
that size. The terminal partial block never counts. -/
theorem sum_candidateWeight_fixed_level_le {N J : ℕ} {hf : ℝ} (hhf : 0 ≤ hf)
    (j : Level J) : (∑ s : Site N, candidateWeight hf s j) ≤ (N:ℝ)*hf := by
  classical
  let d := cells j.val
  let A := (Finset.univ : Finset (Site N)).filter fun s => Allowed N J s.val j.val
  have hd : 0 < d := cells_pos _
  have hAllowed (s : A) : Allowed N J s.val.val j.val :=
    (Finset.mem_filter.mp s.property).2
  let f : A → Fin (N/d) := fun s =>
    ⟨s.val.val/d, Nat.lt_of_succ_le (by
      apply (Nat.le_div_iff_mul_le hd).2
      change (s.val.val / d + 1)*d ≤ N
      rw [Nat.add_mul,Nat.div_mul_cancel (hAllowed s).2.1,one_mul]
      exact (hAllowed s).2.2)⟩
  have hInj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Fin.ext
    have he : s.val.val/d = t.val.val/d := congrArg Fin.val h
    exact (Nat.div_mul_cancel (hAllowed s).2.1).symm.trans
      ((congrArg (fun q => q*d) he).trans (Nat.div_mul_cancel (hAllowed t).2.1))
  have hCard : A.card ≤ N/d := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hInj
  have htot : A.card*d ≤ N :=
    (Nat.mul_le_mul_right d hCard).trans (Nat.div_mul_le_self N d)
  unfold candidateWeight
  rw [← Finset.sum_filter]
  change (∑ _ ∈ A, step hf j.val) ≤ _
  rw [Finset.sum_const,nsmul_eq_mul]
  change (A.card:ℝ)*((d:ℝ)*hf) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast htot) hhf

/-- Both the full allowed-candidate ledger and the maximum-capacity
ledger are bounded by horizon times the number of dyadic scales. -/
theorem sum_capacity_and_candidates_le {N J : ℕ} {hf : ℝ} (hhf : 0 ≤ hf) :
    (∑ s : Site N, availableWeight J hf s) ≤ (∑ s : Site N, ∑ j : Level J, candidateWeight hf s j) ∧
    (∑ s : Site N, ∑ j : Level J, candidateWeight hf s j) ≤ (J+1:ℝ)*((N:ℝ)*hf) := by
  classical
  constructor
  · apply Finset.sum_le_sum
    intro s _
    by_cases hs : s.val < N
    · let j : Level J := ⟨capacity J s.val hs,Nat.lt_succ_of_le (capacity_mem hs).1⟩
      have he : candidateWeight hf s j = availableWeight J hf s := by
        unfold candidateWeight availableWeight
        rw [ite_eq_left (capacity_mem hs), dite_eq_left hs]
      rw [← he]
      exact Finset.single_le_sum (fun j _ => candidateWeight_nonneg hhf s j) (Finset.mem_univ j)
    · simp only [availableWeight,hs,dite_false]
      exact Finset.sum_nonneg fun j _ => candidateWeight_nonneg hhf s j
  · rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Level J, (N:ℝ)*hf := Finset.sum_le_sum fun j _ => sum_candidateWeight_fixed_level_le hhf j
      _ = _ := by simp [nsmul_eq_mul]

end SqrtDiffusion.Algorithm.UniformDyadicSelector
