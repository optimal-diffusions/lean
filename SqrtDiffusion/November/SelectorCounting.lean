import SqrtDiffusion.Algorithm.UniformDyadicProgress

open Set Finset
open SqrtDiffusion.Algorithm.UniformDyadicSelector

namespace SqrtDiffusion.November

/-- Deterministic interior indices at a fixed bisection scale, exactly the four
restrictions in eq:counting-interior-pairs in addition to catalogue membership. -/
noncomputable def interiorIndices (N J j : ℕ) (a hf A : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter fun i ↦ Allowed N J i j ∧ 0 < j ∧ step hf j ≤ step hf J / A ∧
    a ≤ site a hf i - step hf j ∧ site a hf i + A * step hf j ≤ site a hf N

noncomputable def interiorStarts (N J j : ℕ) (a hf A : ℝ) : Finset ℝ :=
  (interiorIndices N J j a hf A).image (site a hf)

theorem interiorStarts_card (N J j : ℕ) (a hf A : ℝ) :
    (interiorStarts N J j a hf A).card ≤ N := by
  classical
  calc
    _ ≤ _ := card_image_le
    _ ≤ (range N).card := card_le_card (filter_subset _ _)
    _ = N := card_range N

theorem interior_windows_subset (N J j : ℕ) (a hf A : ℝ) (hh : 0 < hf)
    {s : ℝ} (hs : s ∈ interiorStarts N J j a hf A) :
    Ioc (s - (2 : ℝ) ^ j * hf) s ⊆ Icc a (site a hf N) := by
  classical
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  obtain ⟨_, hallow, _, _, hleft, _⟩ := mem_filter.mp hi
  have h := (allowed_iff_physical (uMin := a) hh).mp hallow
  have hlen : step hf j = (2 : ℝ) ^ j * hf := by simp [step, cells]
  rw [← hlen]
  intro r hr
  exact ⟨hleft.trans hr.1.le, hr.2.trans ((le_add_of_nonneg_right (step_pos hh j).le).trans h.2.2)⟩

theorem interior_windows_disjoint (N J j : ℕ) (a hf A : ℝ) (hh : 0 < hf) :
    PairwiseDisjoint (↑(interiorStarts N J j a hf A) : Set ℝ)
      (fun s ↦ Ioc (s - (2 : ℝ) ^ j * hf) s) := by
  classical
  have ordered {i k : ℕ} (hi : i ∈ interiorIndices N J j a hf A)
      (hk : k ∈ interiorIndices N J j a hf A) (hik : i < k) :
      site a hf i ≤ site a hf k - (2 : ℝ) ^ j * hf := by
    have sep := end_le_next_aligned (mem_filter.mp hi).2.1.2.1 (mem_filter.mp hk).2.1.2.1 hik
    have hcast : (i : ℝ) + 2 ^ j ≤ k := by exact_mod_cast sep
    dsimp [site]
    nlinarith [mul_le_mul_of_nonneg_right hcast hh.le]
  intro s hs t ht hst
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
  by_cases hik : i < k
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge (h₁.2.trans (ordered hi hk hik))) h₂.1
  · have hki : k < i := lt_of_le_of_ne (le_of_not_gt hik) (fun eq ↦ hst (congrArg _ eq.symm))
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge (h₂.2.trans (ordered hk hi hki))) h₁.1

/-- Every permitted ancestor strictly larger than the selected interval
inherits the manuscript threshold from the selector's true-covariance lower bound. -/
theorem omitted_ancestor_high {N J i k : ℕ} (hi : i < N) {hf σ estimate cov : ℝ}
    (hh : 0 < hf) (hσ : 0 < σ) (ha : Allowed N J i k)
    (small : chooseLevel J i hi hf σ estimate < k)
    (hlo : (3/4 : ℝ) * cov - σ / (8 * step hf (capacity J i hi)) ≤ estimate)
    (hhi : estimate ≤ (5/4 : ℝ) * cov + σ / (8 * step hf (capacity J i hi))) :
    σ / (4 * step hf k) < cov := by
  have bad := (covariance_bounds hi hh hσ hlo hhi).2 (small.trans_le (le_capacity hi ha))
  have mono := step_le_of_le hh.le small.le
  exact (div_le_div_of_nonneg_left hσ.le (mul_pos (by norm_num) (step_pos hh _))
    (mul_le_mul_of_nonneg_left mono (by norm_num))).trans_lt bad

end SqrtDiffusion.November
