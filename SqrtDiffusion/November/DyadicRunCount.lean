import SqrtDiffusion.Algorithm.UniformDyadicProgress
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

open Finset SqrtDiffusion.Algorithm.UniformDyadicSelector

namespace SqrtDiffusion.November

open scoped Classical

/-- Identifiers of the full grid blocks of level j whose starts lie in [i,i+d). -/
private def crossed (N j i d : ℕ) : Finset ℕ :=
  (range (N / cells j)).filter fun b ↦ i ≤ cells j * b ∧ cells j * b < i + d

/-- Number of full level-j blocks whose left endpoints have already been passed. -/
private def passed (N j i : ℕ) : ℕ :=
  ((range (N / cells j)).filter fun b ↦ cells j * b < i).card

private theorem passed_add (N j i d : ℕ) :
    passed N j (i+d) = passed N j i + (crossed N j i d).card := by
  let before := (range (N / cells j)).filter fun b ↦ cells j * b < i
  have hu : (range (N / cells j)).filter (fun b ↦ cells j * b < i+d) = before ∪ crossed N j i d := by
    ext b
    simp only [before, crossed, mem_union, mem_filter, mem_range]
    omega
  have hd : Disjoint before (crossed N j i d) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    exact (not_le_of_gt (mem_filter.mp hb).2) (mem_filter.mp hc).2.1
  exact (congrArg card hu).trans (card_union_of_disjoint hd)

private theorem crossed_fine {N i k j : ℕ} (hj : j ≤ k) (hi : cells k ∣ i)
    (hend : i + cells k ≤ N) : (crossed N j i (cells k)).card = cells k / cells j := by
  have hd : cells j ∣ cells k := pow_dvd_pow 2 hj
  obtain ⟨x,hx⟩ := hd.trans hi
  obtain ⟨y,hy⟩ := hd
  have hp := cells_pos j
  have hxy : x+y ≤ N / cells j := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [hx,hy] at hend
    simpa [Nat.add_mul, Nat.mul_comm] using hend)
  have heq : crossed N j i (cells k) = Ico x (x+y) := by
    ext b
    simp only [crossed, mem_filter, mem_range, mem_Ico, hx, hy, ← Nat.mul_add,
      Nat.mul_le_mul_left_iff hp, Nat.mul_lt_mul_left hp]
    omega
  rw [heq, Nat.card_Ico, hy, Nat.mul_div_cancel_left _ hp]
  omega

private theorem crossed_coarse {N J i k j : ℕ} (hj : k < j) (hjJ : j ≤ J)
    (hi : cells k ∣ i) : (crossed N j i (cells k)).card = if Allowed N J i j then 1 else 0 := by
  classical
  have onlyStart {b : ℕ} (hb : b ∈ crossed N j i (cells k)) : cells j * b = i := by
    have hr := (mem_filter.mp hb).2
    have hd : cells k ∣ cells j * b := (pow_dvd_pow 2 hj.le).trans ⟨b,rfl⟩
    by_contra! hne
    have hlt : i < cells j * b := lt_of_le_of_ne hr.1 (Ne.symm hne)
    exact (not_le_of_gt hr.2) (end_le_next_aligned hi hd hlt)
  have fits {b : ℕ} (hb : b ∈ range (N / cells j)) : cells j * b + cells j ≤ N := by
    have h := (Nat.le_div_iff_mul_le (cells_pos j)).mp (Nat.succ_le_of_lt (mem_range.mp hb))
    simpa [Nat.succ_mul, Nat.mul_comm] using h
  by_cases ha : Allowed N J i j
  · obtain ⟨b,hb⟩ := ha.2.1
    have eqs : crossed N j i (cells k) = {b} := by
      ext c
      constructor
      · intro h
        apply mem_singleton.mpr
        exact Nat.eq_of_mul_eq_mul_left (cells_pos j) ((onlyStart h).trans hb)
      · intro hc
        obtain rfl := mem_singleton.mp hc
        apply mem_filter.mpr
        refine ⟨mem_range.mpr ?_, ?_, ?_⟩
        · apply Nat.lt_of_succ_le
          apply (Nat.le_div_iff_mul_le (cells_pos j)).mpr
          simpa [hb, Nat.succ_mul, Nat.mul_comm] using ha.2.2
        · exact hb.le
        · rw [← hb]; exact Nat.lt_add_of_pos_right (cells_pos k)
    simp [eqs,ha]
  · have eqs : crossed N j i (cells k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have he := onlyStart hb
      exact ha ⟨hjJ, ⟨b, he.symm⟩, he ▸ fits (mem_filter.mp hb).1⟩
    simp [eqs,ha]

private theorem fine_sum (J k : ℕ) (hk : k ≤ J) :
    (∑ j ∈ range J, if j+1 ≤ k then cells k / cells (j+1) else 0) + 1 = cells k := by
  induction J generalizing k with
  | zero =>
    have hz : k = 0 := by omega
    subst k
    simp [cells]
  | succ J ih =>
    cases k with
    | zero => simp [cells]
    | succ k =>
      rw [sum_range_succ']
      simp only [Nat.succ_le_succ_iff, Nat.zero_add, Nat.zero_le, ↓reduceIte]
      have hterm (j : ℕ) : cells (k+1) / cells (j+1+1) = cells k / cells (j+1) := by
        rw [cells_succ k, cells_succ (j+1), Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      simp_rw [hterm]
      have hfirst : cells (k+1) / cells 1 = cells k := by
        change cells (k+1) / 2 = cells k
        rw [cells_succ, Nat.mul_div_cancel_left _ (by decide)]
      rw [hfirst, cells_succ]
      have H := ih k (by omega)
      omega

/-- One unit per full block split above the chosen level, indexed by its unique left start. -/
noncomputable def omitted (N J i k : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ range J, if k < j+1 ∧ Allowed N J i (j+1) then 1 else 0

private theorem step_balance {N J i k : ℕ} (ha : Allowed N J i k) :
    1 + ∑ j ∈ range J, (crossed N (j+1) i (cells k)).card = cells k + omitted N J i k := by
  classical
  have heq (j : ℕ) (hj : j ∈ range J) :
      (crossed N (j+1) i (cells k)).card =
      (if j+1 ≤ k then cells k / cells (j+1) else 0) +
      (if k < j+1 ∧ Allowed N J i (j+1) then 1 else 0) := by
    by_cases h : j+1 ≤ k
    · simp [crossed_fine h ha.2.1 ha.2.2,h,not_lt_of_ge h]
    · simp [crossed_coarse (lt_of_not_ge h) (Nat.succ_le_of_lt (mem_range.mp hj)) ha.2.1,h,lt_of_not_ge h]
  rw [sum_congr rfl heq, sum_add_distrib]
  unfold omitted
  have H := fine_sum J k ha.1
  omega


/-- A maximal permitted root at level J is a full coarse block. At a lower
level, the last block is maximal exactly when it has no sibling. -/
def rootCount (N J : ℕ) : ℕ :=
  N / cells J + ∑ j ∈ range J, (N / cells j) % 2

theorem rootCount_le (N J : ℕ) : rootCount N J ≤ N / cells J + J := by
  unfold rootCount
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _j ∈ range J, 1 := sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    _ = _ := by simp

private theorem roots_balance (N J : ℕ) :
    rootCount N J + ∑ j ∈ range J, N / cells (j+1) = N := by
  induction J with
  | zero => simp [rootCount,cells]
  | succ J ih =>
    have hi : N / cells (J+1) = (N / cells J) / 2 := by
      rw [Nat.div_div_eq_div_mul,cells_succ,Nat.mul_comm (cells J) 2]
    unfold rootCount at *
    rw [sum_range_succ, sum_range_succ, hi]
    have := Nat.div_add_mod (N / cells J) 2
    omega

/-- First terminal visit, before any padding of the run. -/
noncomputable def fullVisits (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) : ℕ :=
  Nat.find (show ∃ t, run N J hf σ est t = N from ⟨N, run_terminal ..⟩)

theorem run_fullVisits (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    run N J hf σ est (fullVisits N J hf σ est) = N := Nat.find_spec (p := fun t ↦ run N J hf σ est t = N) _

theorem run_lt_before_full {N J : ℕ} {hf σ : ℝ} {est : ℕ → ℝ} {t : ℕ}
    (ht : t < fullVisits N J hf σ est) : run N J hf σ est t < N :=
  lt_of_le_of_ne (run_le ..) (Nat.find_min (p := fun u ↦ run N J hf σ est u = N) _ ht)

noncomputable def runLevel (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) (t : ℕ) : ℕ :=
  if hi : run N J hf σ est t < N then chooseLevel J _ hi hf σ (est t) else 0

theorem runLevel_valid {N J : ℕ} {hf σ : ℝ} {est : ℕ → ℝ} {t : ℕ}
    (ht : t < fullVisits N J hf σ est) :
    Allowed N J (run N J hf σ est t) (runLevel N J hf σ est t) := by
  have hi := run_lt_before_full ht
  simpa [runLevel,hi] using (chooseLevel_valid (J := J) hi hf σ (est t)).1

theorem run_succ_before_full {N J : ℕ} {hf σ : ℝ} {est : ℕ → ℝ} {t : ℕ}
    (ht : t < fullVisits N J hf σ est) :
    run N J hf σ est (t+1) = run N J hf σ est t + cells (runLevel N J hf σ est t) := by
  simp [run,nextIndex,runLevel,run_lt_before_full ht]

theorem run_strict_before_full {N J : ℕ} {hf σ : ℝ} {est : ℕ → ℝ} {s t : ℕ}
    (hst : s < t) (ht : t ≤ fullVisits N J hf σ est) :
    run N J hf σ est s < run N J hf σ est t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hx : run N J hf σ est t < run N J hf σ est (t+1) := by
      rw [run_succ_before_full (by omega : t < fullVisits N J hf σ est)]
      exact Nat.lt_add_of_pos_right (cells_pos _)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hst) with h | rfl
    · exact (ih h (by omega)).trans hx
    · exact hx

/-- The full run counts one leaf per maximal root and one additional leaf per
omitted full ancestor at a selected left endpoint. -/
theorem fullVisits_eq_roots_add_omitted (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    fullVisits N J hf σ est = rootCount N J +
      ∑ t ∈ range (fullVisits N J hf σ est),
        omitted N J (run N J hf σ est t) (runLevel N J hf σ est t) := by
  let idx := run N J hf σ est
  let lev := runLevel N J hf σ est
  let K := fullVisits N J hf σ est
  have prefixBalance (t : ℕ) (ht : t ≤ K) :
      t + ∑ j ∈ range J, passed N (j+1) (idx t) =
        idx t + ∑ u ∈ range t, omitted N J (idx u) (lev u) := by
    induction t with
    | zero => simp [idx,run,passed]
    | succ t ih =>
      have ht' : t < fullVisits N J hf σ est := ht
      have hnext : idx (t+1) = idx t + cells (lev t) := run_succ_before_full ht'
      rw [hnext, sum_range_succ (f := fun u ↦ omitted N J (idx u) (lev u))]
      simp_rw [passed_add]
      rw [sum_add_distrib]
      have bal := step_balance (runLevel_valid ht')
      change 1 + ∑ j ∈ range J, (crossed N (j+1) (idx t) (cells (lev t))).card =
        cells (lev t) + omitted N J (idx t) (lev t) at bal
      have old := ih (by omega)
      omega
  have hK := prefixBalance K le_rfl
  have hend : idx K = N := run_fullVisits ..
  rw [hend] at hK
  have hp (j : ℕ) : passed N j N = N / cells j := by
    unfold passed
    rw [filter_eq_self.mpr,card_range]
    intro b hb
    have h := (Nat.le_div_iff_mul_le (cells_pos j)).mp (Nat.succ_le_of_lt (mem_range.mp hb))
    rw [Nat.succ_mul, Nat.mul_comm b (cells j)] at h
    have := cells_pos j
    omega
  simp_rw [hp] at hK
  have hr := roots_balance N J
  change K = rootCount N J + ∑ t ∈ range K, omitted N J (idx t) (lev t)
  omega

/-- A capped run processes the same prefix, including completion on visit M. -/
theorem capped_run_terminal_iff (N J M : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    run N J hf σ est (min M (fullVisits N J hf σ est)) = N ↔ fullVisits N J hf σ est ≤ M := by
  constructor
  · intro h
    exact (Nat.find_min' (p := fun t ↦ run N J hf σ est t = N) _ h).trans (min_le_left ..)
  · intro h
    rw [min_eq_right h,run_fullVisits]


/-- The zero estimate always takes the largest permitted aligned interval.
Its full trace enumerates the roots, including the terminal binary remainder. -/
theorem largest_run_count (N J : ℕ) (hf σ : ℝ) (hσ : 0 ≤ σ) :
    fullVisits N J hf σ (fun _ ↦ 0) = rootCount N J := by
  rw [fullVisits_eq_roots_add_omitted]
  suffices h : ∀ t ∈ range (fullVisits N J hf σ (fun _ ↦ 0)),
      omitted N J (run N J hf σ (fun _ ↦ 0) t) (runLevel N J hf σ (fun _ ↦ 0) t) = 0 by
    rw [sum_eq_zero h,add_zero]
  intro t ht
  have hi := run_lt_before_full (mem_range.mp ht)
  unfold omitted
  apply sum_eq_zero
  intro j _
  have hn : ¬(runLevel N J hf σ (fun _ ↦ 0) t < j+1 ∧
      Allowed N J (run N J hf σ (fun _ ↦ 0) t) (j+1)) := by
    rintro ⟨hl,ha⟩
    rw [runLevel, dite_eq_left hi, chooseLevel_zero_estimate hi hf hσ] at hl
    exact (not_lt_of_ge (le_capacity hi ha)) hl
  simp [hn]

/-- Every processed prefix advances by at most its length times the largest
dyadic step. A cap large enough to span the horizon therefore retains this
lower bound whether the execution finishes or exhausts the allowance. -/
theorem capped_visit_floor (N J M : ℕ) (hf σ : ℝ) (est : ℕ → ℝ)
    (hM : N ≤ M * cells J) :
    N ≤ min M (fullVisits N J hf σ est) * cells J := by
  have countPrefix (t : ℕ) (ht : t ≤ fullVisits N J hf σ est) :
      run N J hf σ est t ≤ t * cells J := by
    induction t with
    | zero => simp [run]
    | succ t ih =>
      have before : t < fullVisits N J hf σ est := ht
      have hi := ih before.le
      have hl := (runLevel_valid before).1
      have hc : cells (runLevel N J hf σ est t) ≤ cells J :=
        Nat.pow_le_pow_right (by decide) hl
      rw [run_succ_before_full before,Nat.succ_mul]
      exact Nat.add_le_add hi hc
  have full := countPrefix (fullVisits N J hf σ est) le_rfl
  rw [run_fullVisits] at full
  rcases le_total M (fullVisits N J hf σ est) with h|h
  · simpa [min_eq_left h] using hM
  · simpa [min_eq_right h] using full

end SqrtDiffusion.November
