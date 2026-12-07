import SqrtDiffusion.November.RunReserves

open Finset SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped Classical
namespace SqrtDiffusion.November

/-- A level-j interior site starts a distinct complete aligned block. Level zero
has no omitted ancestors and contributes no stochastic comparison. -/
theorem visit_interior_blocks (N J j : ℕ) (a hf A : ℝ) :
    (interiorStarts N J j a hf A).card ≤ if j=0 then 0 else N/cells j := by
  classical
  unfold interiorStarts
  refine card_image_le.trans ?_
  by_cases hj : j=0
  · subst j
    simp [interiorIndices]
  rw [ite_eq_right hj]
  let S := interiorIndices N J j a hf A
  have allowed {i} (hi : i∈S) : Allowed N J i j := (mem_filter.mp hi).2.1
  have maps {i} (hi : i∈S) : i/cells j ∈ range (N/cells j) := by
    have ha := allowed hi
    obtain ⟨b,hb⟩ := ha.2.1
    rw [hb,Nat.mul_div_cancel_left _ (cells_pos j),mem_range]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (cells_pos j)).mpr
    simpa [hb,Nat.succ_mul,Nat.mul_comm] using ha.2.2
  have inj : Set.InjOn (fun i ↦ i/cells j) (↑S : Set ℕ) := by
    intro i hi k hk eq
    rw [← Nat.mul_div_cancel_left' (allowed hi).2.1,← Nat.mul_div_cancel_left' (allowed hk).2.1]
    exact congrArg (cells j * ·) eq
  simpa using card_le_card_of_injOn (fun i ↦ i/cells j) (fun _ hi ↦ maps hi) inj

/-- The actual interior windows over all scales pay at most N−floor(N/2^J)
comparisons. This remains valid on a truncated grid and at J=0. -/
theorem visit_interior_pairs_total (N J : ℕ) (a hf A : ℝ) :
    (∑ j ∈ range (J+1), (interiorStarts N J j a hf A).card) + N/cells J ≤ N := by
  have geo (k : ℕ) : (∑ j ∈ range (k+1), if j=0 then 0 else N/cells j) + N/cells k ≤ N := by
    induction k with
    | zero => simp [cells]
    | succ k ih =>
      rw [sum_range_succ,ite_eq_right (Nat.succ_ne_zero k)]
      have eq : N/cells (k+1) = N/cells k/2 := by rw [Nat.div_div_eq_div_mul,cells_succ,Nat.mul_comm 2]
      rw [eq]
      omega
  exact (Nat.add_le_add_right (sum_le_sum (fun j _ ↦ visit_interior_blocks N J j a hf A)) _).trans (geo J)

/-- Only the upper estimate on visits with a rejected parent is needed. The
allowance is expressed at the chosen step, so a per-site upper tail suffices. -/
theorem lower_stepsize_of_rejected_upper {N J : ℕ} {a hf σ : ℝ}
    {est : ℕ → ℝ} {F : ℝ → ℝ} (hh : 0<hf)
    (upper : ∀ t (ht : t<fullVisits N J hf σ est),
      runLevel N J hf σ est t < capacity J _ (run_lt_before_full ht) →
      est t ≤ (5/4)*F (site a hf (run N J hf σ est t)) +
        3*σ/(16*step hf (runLevel N J hf σ est t))) :
    LowerStepsize N J a hf σ est F := by
  intro t ht small
  have hi := run_lt_before_full ht
  have rej := parent_rejected (hf := hf) (σ := σ) (F := est t) hi
    (by simpa [runLevel,hi] using small)
  let h := step hf (runLevel N J hf σ est t)
  have hpos : 0<h := step_pos hh _
  have hr : σ < 2*h*est t := by simpa [h,runLevel,hi,step_succ] using rej
  have hu := upper t ht small
  change est t ≤ _+3*σ/(16*h) at hu
  have hu' := mul_le_mul_of_nonneg_right hu hpos.le
  have cancel : 3*σ/(16*h)*h = 3*σ/16 := by field_simp
  rw [add_mul,cancel] at hu'
  apply (div_lt_iff₀ (mul_pos (by norm_num) hpos)).mpr
  nlinarith only [hr,hu']

end SqrtDiffusion.November
