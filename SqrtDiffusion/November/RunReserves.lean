import SqrtDiffusion.November.DyadicRunCount
import SqrtDiffusion.November.SelectorCounting
import SqrtDiffusion.November.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped Classical

namespace SqrtDiffusion.November

/-- Times before first termination that omit a full aligned level-j ancestor. -/
noncomputable def ancestorVisits (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (range (fullVisits N J hf σ est)).filter (fun t ↦ runLevel N J hf σ est t < j ∧
    Allowed N J (run N J hf σ est t) j)

theorem fullVisits_eq_roots_add_scales (N J : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    fullVisits N J hf σ est = rootCount N J +
      ∑ j ∈ range (J+1), (ancestorVisits N J hf σ est j).card := by
  rw [fullVisits_eq_roots_add_omitted]
  congr 1
  unfold omitted ancestorVisits
  rw [sum_comm,sum_range_succ' (f := fun j ↦ ((range (fullVisits N J hf σ est)).filter
    (fun t ↦ runLevel N J hf σ est t < j ∧ Allowed N J (run N J hf σ est t) j)).card)]
  simp only [Nat.not_lt_zero, false_and,filter_false,card_empty,add_zero]
  exact sum_congr rfl fun _ _ ↦ (card_filter ..).symm

private theorem block_maps {N J j : ℕ} {hf σ : ℝ} {est : ℕ → ℝ} {t : ℕ}
    (ht : t ∈ ancestorVisits N J hf σ est j) :
    run N J hf σ est t / cells j ∈ range (N / cells j) := by
  obtain ⟨_,_,ha⟩ := mem_filter.mp ht
  obtain ⟨b,hb⟩ := ha.2.1
  rw [hb,Nat.mul_div_cancel_left _ (cells_pos j),mem_range]
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (cells_pos j)).mpr
  simpa [hb,Nat.succ_mul,Nat.mul_comm] using ha.2.2

private theorem block_inj (N J j : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    Set.InjOn (fun t ↦ run N J hf σ est t / cells j) ↑(ancestorVisits N J hf σ est j) := by
  intro t ht u hu he
  obtain ⟨ht',_,hta⟩ := mem_filter.mp ht
  obtain ⟨hu',_,hua⟩ := mem_filter.mp hu
  have hi : run N J hf σ est t = run N J hf σ est u := by
    rw [← Nat.mul_div_cancel_left' hta.2.1,← Nat.mul_div_cancel_left' hua.2.1]
    exact congrArg (cells j * ·) he
  rcases lt_trichotomy t u with h | h | h
  · exact False.elim ((run_strict_before_full h (mem_range.mp hu').le).ne hi)
  · exact h
  · exact False.elim ((run_strict_before_full h (mem_range.mp ht').le).ne hi.symm)

theorem ancestorVisits_card_le_blocks (N J j : ℕ) (hf σ : ℝ) (est : ℕ → ℝ) :
    (ancestorVisits N J hf σ est j).card ≤ N / cells j := by
  simpa using card_le_card_of_injOn (fun t ↦ run N J hf σ est t / cells j)
    (fun _ ht ↦ block_maps ht) (block_inj N J j hf σ est)

/-- The two ends of a scale cost at most A+1 starts. Blocks outside this finite
reserve have the full backward and forward windows required for persistence. -/
private def boundaryBlocks (N j A : ℕ) : Finset ℕ :=
  insert 0 (Ico (N / cells j - A) (N / cells j))

private theorem boundary_card (N j A : ℕ) : (boundaryBlocks N j A).card ≤ A+1 := by
  refine (card_insert_le ..).trans ?_
  rw [Nat.card_Ico]
  omega

private theorem interior_of_not_boundary {N J j A t : ℕ} (a : ℝ) {hf σ : ℝ} {est : ℕ → ℝ}
    (hfpos : 0 < hf) (ht : t ∈ ancestorVisits N J hf σ est j)
    (hscale : step hf j ≤ step hf J / A)
    (hb : run N J hf σ est t / cells j ∉ boundaryBlocks N j A) :
    site a hf (run N J hf σ est t) ∈ interiorStarts N J j a hf A := by
  let i := run N J hf σ est t
  let b := i / cells j
  have hi : i = cells j * b := (Nat.mul_div_cancel_left' (mem_filter.mp ht).2.2.2.1).symm
  have hbr : b < N / cells j := mem_range.mp (block_maps ht)
  change b ∉ boundaryBlocks N j A at hb
  simp only [boundaryBlocks,mem_insert,mem_Ico] at hb
  have hbl : 1 ≤ b := Nat.pos_of_ne_zero (fun e ↦ hb (Or.inl e))
  have hleft : b < N / cells j - A := lt_of_not_ge (fun h ↦ hb (Or.inr ⟨h,hbr⟩))
  have hbr' : b + A ≤ N / cells j := by omega
  have left : cells j ≤ i := hi ▸ Nat.le_mul_of_pos_right _ hbl
  have right : i + A * cells j ≤ N := by
    have h := (Nat.le_div_iff_mul_le (cells_pos j)).mp hbr'
    simpa [hi,Nat.add_mul,Nat.mul_comm b (cells j)] using h
  obtain ⟨ht',hlt,ha⟩ := mem_filter.mp ht
  apply mem_image.mpr
  refine ⟨i, mem_filter.mpr ⟨mem_range.mpr (run_lt_before_full (mem_range.mp ht')),ha,
    Nat.zero_lt_of_lt hlt,hscale,?_,?_⟩,rfl⟩
  · have h : ((cells j : ℕ) : ℝ) ≤ i := by exact_mod_cast left
    dsimp [site,step]
    linarith [mul_le_mul_of_nonneg_right h hfpos.le]
  · have h : (i : ℝ) + (A : ℝ) * (cells j : ℝ) ≤ N := by exact_mod_cast right
    dsimp [site,step]
    nlinarith [mul_le_mul_of_nonneg_right h hfpos.le]

/-- The lower half of the manuscript stepsize event, required only on visited
states and only if the selected step is strictly below its capacity. -/
def LowerStepsize (N J : ℕ) (a hf σ : ℝ) (est : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ t (ht : t < fullVisits N J hf σ est),
    runLevel N J hf σ est t < capacity J _ (run_lt_before_full ht) →
      σ / (4 * step hf (runLevel N J hf σ est t)) < F (site a hf (run N J hf σ est t))

private theorem high_of_hit {N J j t : ℕ} {a hf σ : ℝ} {est F}
    (hh : 0 < hf) (hσ : 0 < σ) (hg : LowerStepsize N J a hf σ est F)
    (ht : t ∈ ancestorVisits N J hf σ est j) :
    σ / (4 * step hf j) < F (site a hf (run N J hf σ est t)) := by
  obtain ⟨ht',hlt,ha⟩ := mem_filter.mp ht
  have hc := hg t (mem_range.mp ht') (hlt.trans_le (le_capacity (run_lt_before_full (mem_range.mp ht')) ha))
  exact (div_le_div_of_nonneg_left hσ.le (mul_pos (by norm_num) (step_pos hh _))
    (mul_le_mul_of_nonneg_left (step_le_of_le hh.le hlt.le) (by norm_num))).trans_lt hc

theorem fine_scale_reserve {N J j A : ℕ} (a hf σ : ℝ) (est : ℕ → ℝ) (F : ℝ → ℝ)
    (hh : 0 < hf) (hσ : 0 < σ) (hg : LowerStepsize N J a hf σ est F)
    (hscale : step hf j ≤ step hf J / A) :
    ((ancestorVisits N J hf σ est j).card : ℝ) ≤ (A + 1 : ℕ) +
      ∑ s ∈ interiorStarts N J j a hf A, (if σ / (4 * step hf j) < F s then (1 : ℝ) else 0) := by
  let V := ancestorVisits N J hf σ est j
  let block := fun t ↦ run N J hf σ est t / cells j
  let edge := fun t ↦ block t ∈ boundaryBlocks N j A
  let starts := interiorStarts N J j a hf A
  let large := starts.filter fun s ↦ σ / (4 * step hf j) < F s
  have hb : (V.filter edge).card ≤ A+1 :=
    (card_le_card_of_injOn block (fun _ ht ↦ (mem_filter.mp ht).2)
      ((block_inj N J j hf σ est).mono (filter_subset _ _))).trans (boundary_card ..)
  have hinner : (V.filter fun t ↦ ¬edge t).card ≤ large.card := by
    apply card_le_card_of_injOn (fun t ↦ site a hf (run N J hf σ est t))
    · intro t ht
      obtain ⟨hv,hn⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨interior_of_not_boundary a hh hv hscale hn, high_of_hit hh hσ hg hv⟩
    · intro t ht u hu he
      have hi : run N J hf σ est t = run N J hf σ est u := by
        dsimp [site] at he
        exact_mod_cast (mul_right_cancel₀ hh.ne' (add_left_cancel he))
      exact block_inj N J j hf σ est (mem_filter.mp ht).1 (mem_filter.mp hu).1 (congrArg (· / cells j) hi)
  have H : V.card ≤ A+1+large.card := by
    have h := card_filter_add_card_filter_not (s := V) edge
    omega
  have hr : (V.card : ℝ) ≤ ((A+1 : ℕ) : ℝ) + (large.card : ℝ) := by exact_mod_cast H
  unfold large at hr
  rw [card_filter] at hr
  push_cast at hr ⊢
  exact hr


private theorem block_ratio (N j : ℕ) (hf : ℝ) (hh : 0 < hf) :
    ((N / cells j : ℕ) : ℝ) ≤ ((N : ℝ) * hf) / step hf j := by
  apply (le_div_iff₀ (step_pos hh _)).mpr
  have h : ((N / cells j : ℕ) : ℝ) * (cells j : ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N (cells j)
  simpa [step,mul_assoc] using mul_le_mul_of_nonneg_right h hh.le

/-- Sum of all candidate intervals at scales h>hc/A, independent of visits. -/
theorem coarse_scale_reserve (N J A : ℕ) (hf : ℝ) (hh : 0 < hf) (hA : 0 < A) :
    (∑ j ∈ range (J+1), if step hf J / A < step hf j then ((N / cells j : ℕ) : ℝ) else 0)
      ≤ (2 * A) * ((N : ℝ) * hf) / step hf J := by
  let hc := step hf J
  have hcpos : 0 < hc := step_pos hh _
  let L := (N : ℝ) * hf
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have bound := dyadic_charge J hf (hc / A) 1 hh (div_pos hcpos hAr) zero_le_one
  calc
    _ ≤ ∑ j ∈ range (J+1), L * (if hc / A / (2 ^ j * hf) < 1 then 1 / (2 ^ j * hf) else 0) := by
      apply sum_le_sum
      intro j _
      have hj : step hf j = (2 : ℝ)^j * hf := by simp [step,cells]
      have htest : hc / A / (2 ^ j * hf) < 1 ↔ hc / A < step hf j := by
        rw [← hj,div_lt_iff₀ (step_pos hh _),one_mul]
      by_cases hs : hc / A < step hf j
      · change (if hc / A < step hf j then _ else _) ≤ _
        rw [ite_eq_left hs,ite_eq_left (htest.mpr hs),← hj]
        simpa [L,div_eq_mul_inv] using block_ratio N j hf hh
      · change (if hc / A < step hf j then _ else _) ≤ _
        rw [ite_eq_right hs,ite_eq_right (fun h ↦ hs (htest.mp h)),mul_zero]
    _ = L * ∑ j ∈ range (J+1), (if hc / A / (2 ^ j * hf) < 1 then 1 / (2 ^ j * hf) else 0) :=
      (mul_sum ..).symm
    _ ≤ L * (2 * 1 / (hc / A)) := mul_le_mul_of_nonneg_left bound hL
    _ = _ := by dsimp [L,hc]; simp only [div_div_eq_mul_div]; ring_nf

/-- Manuscript pre-charge bound for the full physical selector trace. The
coarse reserve uses a geometric sum; the boundary reserve is linear in J. -/
theorem run_count_before_charge (N J A : ℕ) (a hf σ : ℝ) (est : ℕ → ℝ) (F : ℝ → ℝ)
    (hh : 0 < hf) (hσ : 0 < σ) (hA : 0 < A) (hg : LowerStepsize N J a hf σ est F) :
    (fullVisits N J hf σ est : ℝ) ≤
      (1 + 2 * A) * ((N : ℝ) * hf) / step hf J + J + (J + 1 : ℕ) * ((A : ℝ) + 1) +
      ∑ j ∈ range (J+1), ∑ s ∈ interiorStarts N J j a hf A,
        (if σ / (4 * step hf j) < F s then (1 : ℝ) else 0) := by
  let coarse := fun j ↦ if step hf J / A < step hf j then ((N / cells j : ℕ) : ℝ) else 0
  let hits := fun j ↦ ∑ s ∈ interiorStarts N J j a hf A,
    (if σ / (4 * step hf j) < F s then (1 : ℝ) else 0)
  have hscale (j : ℕ) : ((ancestorVisits N J hf σ est j).card : ℝ) ≤ coarse j + (A + 1 : ℕ) + hits j := by
    by_cases hc : step hf J / A < step hf j
    · have h := ancestorVisits_card_le_blocks N J j hf σ est
      have h' : ((ancestorVisits N J hf σ est j).card : ℝ) ≤ ((N / cells j : ℕ) : ℝ) := by exact_mod_cast h
      have hnon : 0 ≤ hits j := sum_nonneg fun _ _ ↦ by split <;> norm_num
      simp only [coarse,hc,↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) (A+1)]
    · simpa only [coarse,hc,↓reduceIte,zero_add,hits] using fine_scale_reserve a hf σ est F hh hσ hg (le_of_not_gt hc)
  have hs := sum_le_sum (s := range (J+1)) (fun j _ ↦ hscale j)
  rw [sum_add_distrib,sum_add_distrib] at hs
  have het := fullVisits_eq_roots_add_scales N J hf σ est
  have hroot : (rootCount N J : ℝ) ≤ ((N / cells J : ℕ) : ℝ) + J := by exact_mod_cast rootCount_le N J
  have hK : (fullVisits N J hf σ est : ℝ) = rootCount N J +
      ∑ j ∈ range (J+1), ((ancestorVisits N J hf σ est j).card : ℝ) := by exact_mod_cast het
  have hcoarse := coarse_scale_reserve N J A hf hh hA
  change ∑ j ∈ range (J+1), coarse j ≤ _ at hcoarse
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  push_cast at hs ⊢
  change _ ≤ _ + ∑ j ∈ range (J+1), hits j
  rw [show (1 + 2 * (A : ℝ)) * ((N : ℝ) * hf) / step hf J =
      ((N : ℝ) * hf) / step hf J + (2 * A) * ((N : ℝ) * hf) / step hf J by ring]
  linarith only [hK,hs,hroot,hcoarse,block_ratio N J hf hh]

end SqrtDiffusion.November
