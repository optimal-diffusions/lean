import SqrtDiffusion.November.RunReserves
import SqrtDiffusion.November.StepOccupation

open MeasureTheory Set Finset SqrtDiffusion.Algorithm.UniformDyadicSelector

namespace SqrtDiffusion.November

/-- Deterministic-time covariance persistence on the original range of levels
and times, including the requirement that the whole comparison step fits. -/
def TwoTimePersistence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → Ω → ℝ)
    (a b hf hc σ Cstar δ : ℝ) : Prop :=
  ∀ r s L : ℝ, 4 * σ / hc ≤ L → L ≤ 4 * σ / hf → a ≤ r → r < s →
    s ≤ r + 4 * σ / L → r + 4 * σ / L ≤ b →
    P.real {ω | F r ω ≤ L ∧ Cstar * L < F s ω} ≤ δ

/-- The exception in the manuscript is a deterministic finite union of events
on the covariance path. No selector input enters its definition. -/
def physicalGridBad {Ω : Type*} (F : ℝ → Ω → ℝ) (N J A : ℕ) (a hf σ : ℝ) : Set Ω :=
  ⋃ j ∈ range (J + 1), ⋃ s ∈ interiorStarts N J j a hf A,
    badWindow F s ((2:ℝ)^j * hf) (σ / (4*((2:ℝ)^j * hf))) ((4*σ/A) / ((2:ℝ)^j * hf))

/-- The random selector affects the count but not the grid exceptional event.
The count is the first hitting time of the terminal fine-grid index in Mathy's
run. Constants are explicit for every cutoff integer A > 16 Cstar. -/
theorem physical_step_occupation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F))
    (N J A : ℕ) (a hf σ Cstar δ : ℝ) (hh : 0 < hf) (hσ : 0 < σ)
    (hC : 1 ≤ Cstar) (hA : 16 * Cstar < A) (hδ : 0 ≤ δ)
    (hint : ∀ ω, IntegrableOn (fun t ↦ F t ω) (Icc a (site a hf N)))
    (hpos : ∀ ω t, t ∈ Icc a (site a hf N) → 0 ≤ F t ω)
    (hp : TwoTimePersistence P F a (site a hf N) hf (step hf J) σ Cstar δ) :
    MeasurableSet (physicalGridBad F N J A a hf σ) ∧
      P.real (physicalGridBad F N J A a hf σ) ≤ (N * (J+1) : ℕ) * (2 * δ) ∧
      ∀ ω (est : ℕ → ℝ), LowerStepsize N J a hf σ est (fun t ↦ F t ω) →
        ω ∉ physicalGridBad F N J A a hf σ → (fullVisits N J hf σ est : ℝ) ≤ (2 * A + 3) *
          (1 + ((N : ℝ) * hf) / step hf J + J + (1 / σ) * occupation a (site a hf N) F ω) := by
  classical
  let b := site a hf N
  let hc := step hf J
  let L := (N : ℝ) * hf
  let base := (1 + 2 * A) * L / hc + J + (J + 1 : ℕ) * ((A : ℝ) + 1)
  let starts := fun j ↦ interiorStarts N J j a hf A
  have hAr : (1 : ℝ) ≤ A := by linarith
  have hAp : 0 < (A : ℝ) := by linarith
  have hAn : 0 < A := by exact_mod_cast hAp
  have hgeom (j : ℕ) s (hs : s ∈ starts j) :
      step hf j ≤ hc / A ∧ a ≤ s - step hf j ∧ s + A * step hf j ≤ b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hi).2.2.2
  have pair (j : ℕ) (_ : j ≤ J) s (hs : s ∈ starts j) r
      (hr : r ∈ Icc (s - 2 ^ j * hf) s) :
      P.real {ω | σ / (4 * (2 ^ j * hf)) < F s ω ∧ F r ω ≤ (4 * σ / A) / (2 ^ j * hf)} ≤ δ := by
    let h := step hf j
    have hlen : (2 : ℝ)^j * hf = h := by simp [h,step,cells]
    rw [hlen] at hr ⊢
    have hhp : 0 < h := step_pos hh _
    have hhc : 0 < hc := step_pos hh _
    obtain ⟨hg,hl,hu⟩ := hgeom j s hs
    change h ≤ hc / A at hg
    let level := (4 * σ / A) / h
    have lp : 0 < level := div_pos (div_pos (by positivity) hAp) hhp
    have dur : 4 * σ / level = A * h := by dsimp [level]; field_simp
    have hCA : Cstar * level ≤ σ / (4*h) := by
      dsimp [level]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hA.le hσ.le]
    have low : level ≤ σ / (4*h) := (le_mul_of_one_le_left lp.le hC).trans hCA
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · have ha := (le_div_iff₀ hAp).mp hg
      have hhf : hf ≤ h := by simpa [h] using step_le_of_le (hf := hf) hh.le (Nat.zero_le j)
      have hd1 : hf ≤ A * h := hhf.trans (le_mul_of_one_le_left hhp.le hAr)
      have H := hp r s level (by
        dsimp [level]; rw [div_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
        (by dsimp [level]; rw [div_div]; exact div_le_div_of_nonneg_left (by positivity) hh hd1)
        ((hl : a ≤ s-h).trans hr.1) hlt (by rw [dur]; linarith [le_mul_of_one_le_left hhp.le hAr,hr.1])
        (by rw [dur]; linarith [hr.2, (hu : s + A * h ≤ b)])
      refine (measureReal_mono (μ := P) ?_).trans H
      intro ω hω
      exact ⟨hω.2,hCA.trans_lt hω.1⟩
    · have he : {ω | σ / (4*h) < F r ω ∧ F r ω ≤ (4 * σ / A) / h} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hw
        exact (not_lt_of_ge (hw.2.trans low)) hw.1
      simpa [he] using hδ
  let len := fun j : ℕ ↦ (2 : ℝ)^j * hf
  let high := fun j ↦ σ / (4 * len j)
  let low := fun j ↦ (4 * σ / A) / len j
  let pairs := (range (J+1)).sigma starts
  have card : pairs.card ≤ N*(J+1) := by
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _j ∈ range (J+1), N := sum_le_sum fun _ _ ↦ interiorStarts_card ..
      _ = _ := by simp [Nat.mul_comm]
  let bad := fun i : (_j : ℕ) × ℝ ↦ badWindow F i.2 (len i.1) (high i.1) (low i.1)
  have eqB : physicalGridBad F N J A a hf σ = ⋃ i ∈ pairs, bad i := by
    ext ω
    simp only [physicalGridBad,Set.mem_iUnion,exists_prop,pairs,Finset.mem_sigma,bad,starts,len,high,low]
    constructor
    · rintro ⟨j,hj,s,hs,hw⟩
      exact ⟨⟨j,s⟩,⟨hj,hs⟩,hw⟩
    · rintro ⟨⟨j,s⟩,⟨hj,hs⟩,hw⟩
      exact ⟨j,hj,s,hs,hw⟩
  refine ⟨eqB ▸ Finset.measurableSet_biUnion _ (fun i _ ↦ measurableSet_badWindow F hF ..),?_,?_⟩
  · rw [eqB]
    exact grid_exception_budget P F hF pairs (fun i ↦ i.2) (fun i ↦ len i.1)
      (fun i ↦ high i.1) (fun i ↦ low i.1) hδ N J card (fun i _ ↦ by dsimp [len]; positivity)
      (fun i hi ↦ pair i.1 (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hi).1)) i.2 (mem_sigma.mp hi).2)
  intro ω est hg hb
  have good j (hj : j ≤ J) s (hs : s ∈ starts j) : ω ∉ badWindow F s (len j) (high j) (low j) :=
    fun hw ↦ hb (mem_iUnion₂.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),mem_iUnion₂.mpr ⟨s,hs,hw⟩⟩)
  have charge := charge_interior_windows F ω a b hf (4 * σ / A) J starts high hh (by positivity)
    (hF.comp measurable_prodMk_right) (hint ω) (hpos ω)
    (fun j _ s hs ↦ interior_windows_subset N J j a hf A hh hs)
    (fun j _ ↦ interior_windows_disjoint N J j a hf A hh) good
  have ratio : 4 / (4 * σ / A) = A / σ := by field_simp
  rw [ratio] at charge
  have count := run_count_before_charge N J A a hf σ est (fun t ↦ F t ω) hh hσ hAn hg
  have H : (fullVisits N J hf σ est : ℝ) ≤ base + A / σ * occupation a b F ω := by
    refine le_trans ?_ (add_le_add (le_refl base) charge)
    simpa only [base,L,hc,starts,high,len,step,cells,Nat.cast_pow,Nat.cast_ofNat] using count
  have ho : 0 ≤ occupation a b F ω := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht ↦ hpos ω t ht))
  have hx : 0 ≤ L / hc := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le) (step_pos hh _).le
  have hz : 0 ≤ (1/σ) * occupation a b F ω := mul_nonneg (by positivity) ho
  let z := 1 / σ * occupation a b F ω
  let x := L / hc
  have H' : (fullVisits N J hf σ est : ℝ) ≤ (1 + 2 * A) * x + J +
      ((J : ℝ) + 1) * ((A : ℝ) + 1) + A * z := by
    dsimp [base] at H
    push_cast at H
    dsimp [x,z]
    convert H using 1; ring
  change _ ≤ (2 * (A : ℝ) + 3) * (1 + x + J + z)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hAp.le, mul_nonneg hAp.le hz,
    (show 0 ≤ x from hx), (show 0 ≤ z from hz), (show 0 ≤ (A : ℝ) * z from mul_nonneg hAp.le hz)]

end SqrtDiffusion.November
