import SqrtDiffusion.November.Counting
import SqrtDiffusion.November.GridException

open MeasureTheory Set Finset

namespace SqrtDiffusion.November

/-- At one scale, disjoint backward windows charge each high starting value
to high-covariance time. Half-open windows handle shared endpoints. -/
theorem charge_one_scale {Ω : Type*} (F : ℝ → Ω → ℝ) (ω : Ω)
    (hm : Measurable (fun t ↦ F t ω)) (starts : Finset ℝ) (a b h high low : ℝ)
    (hh : 0 < h) (inside : ∀ s ∈ starts, Ioc (s - h) s ⊆ Icc a b)
    (disj : PairwiseDisjoint (↑starts : Set ℝ) (fun s ↦ Ioc (s - h) s))
    (good : ∀ s ∈ starts, ω ∉ badWindow F s h high low) :
    ∑ s ∈ starts, (if high < F s ω then (1 : ℝ) else 0) ≤
      (2 / h) * ∫ t in Icc a b, {r | low < F r ω}.indicator (fun _ ↦ (1 : ℝ)) t := by
  classical
  let A := {r | low < F r ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  let W := fun s ↦ Ioc (s - h) s
  have each (s : ℝ) (hs : s ∈ starts) :
      (if high < F s ω then (1 : ℝ) else 0) ≤ (2 / h) * volume.real (A ∩ W s) := by
    split_ifs with hit
    · let ν := volume.restrict (W s)
      have small : (∫ t in Icc (s - h) s, {r | F r ω ≤ low}.indicator (fun _ ↦ (1 : ℝ)) t) ≤ h / 2 :=
        le_of_not_gt (fun hlarge ↦ good s hs ⟨hit, hlarge⟩)
      have hcompl : {r | F r ω ≤ low} = Aᶜ := by ext r; simp [A]
      rw [integral_Icc_eq_integral_Ioc, hcompl, integral_indicator_const _ hA.compl,
        smul_eq_mul, mul_one] at small
      have total := measureReal_add_measureReal_compl (μ := ν) hA
      have hu : ν.real univ = h := by
        rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      have hhigh : h ≤ 2 * ν.real A := by dsimp [ν, W] at *; linarith
      rw [measureReal_restrict_apply hA] at hhigh
      rw [div_mul_eq_mul_div, le_div_iff₀ hh, one_mul]
      exact hhigh
    · exact mul_nonneg (by positivity) measureReal_nonneg
  have d : PairwiseDisjoint (↑starts : Set ℝ) (fun s ↦ A ∩ W s) := by
    intro s hs t ht hst
    exact (disj hs ht hst).mono inter_subset_right inter_subset_right
  have ms : ∀ s ∈ starts, MeasurableSet (A ∩ W s) := fun _ _ ↦ hA.inter measurableSet_Ioc
  have hu : (⋃ s ∈ starts, A ∩ W s) ⊆ A ∩ Icc a b := by
    intro t ht
    obtain ⟨s, hs, ha, hw⟩ := mem_iUnion₂.mp ht
    exact ⟨ha, inside s hs hw⟩
  have me : ∑ s ∈ starts, volume.real (A ∩ W s) ≤ volume.real (A ∩ Icc a b) := by
    rw [← measureReal_biUnion_finset d ms (fun s _ ↦ measure_ne_top_of_subset inter_subset_right
      (measure_Ioc_lt_top.ne))]
    exact measureReal_mono hu (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  calc
    _ ≤ ∑ s ∈ starts, 2 / h * volume.real (A ∩ W s) := sum_le_sum each
    _ = 2 / h * ∑ s ∈ starts, volume.real (A ∩ W s) := (mul_sum ..).symm
    _ ≤ 2 / h * volume.real (A ∩ Icc a b) := mul_le_mul_of_nonneg_left me (by positivity)
    _ = _ := by rw [integral_indicator_const _ hA, measureReal_restrict_apply hA, smul_eq_mul, mul_one]

/-- The deterministic interior contribution in the proof of step-occupation.
The grid supplies the permitted starts and their disjointness at each scale. -/
theorem charge_interior_windows {Ω : Type*} (F : ℝ → Ω → ℝ) (ω : Ω)
    (a b h c : ℝ) (J : ℕ) (starts : ℕ → Finset ℝ) (high : ℕ → ℝ)
    (hh : 0 < h) (hc : 0 < c) (hm : Measurable (fun t ↦ F t ω))
    (hint : IntegrableOn (fun t ↦ F t ω) (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ F t ω)
    (inside : ∀ j ≤ J, ∀ s ∈ starts j, Ioc (s - 2 ^ j * h) s ⊆ Icc a b)
    (disj : ∀ j ≤ J, PairwiseDisjoint (↑(starts j) : Set ℝ) (fun s ↦ Ioc (s - 2 ^ j * h) s))
    (good : ∀ j ≤ J, ∀ s ∈ starts j, ω ∉ badWindow F s (2 ^ j * h) (high j) (c / (2 ^ j * h))) :
    (∑ j ∈ range (J + 1), ∑ s ∈ starts j, (if high j < F s ω then (1 : ℝ) else 0)) ≤
      (4 / c) * ∫ t in Icc a b, F t ω := by
  classical
  let ν := volume.restrict (Icc a b)
  let g := fun (j : ℕ) (t : ℝ) ↦
    if c / (2 ^ j * h) < F t ω then 1 / (2 ^ j * h) else 0
  have gi (j : ℕ) : Integrable (g j) ν := by
    exact (integrable_const _).indicator (measurableSet_lt measurable_const hm)
  have atScale (j : ℕ) (hj : j ∈ range (J + 1)) :
      (∑ s ∈ starts j, (if high j < F s ω then (1 : ℝ) else 0)) ≤ 2 * ∫ t, g j t ∂ν := by
    have hj' : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (charge_one_scale F ω hm _ a b _ _ _ (by positivity) (inside j hj') (disj j hj') (good j hj')).trans_eq ?_
    let A := {r | c / (2 ^ j * h) < F r ω}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hm
    have heq : g j = A.indicator (fun _ ↦ 1 / (2 ^ j * h)) := rfl
    rw [heq, integral_indicator_const _ hA, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul]
    dsimp [ν]
    ring
  calc
    _ ≤ ∑ j ∈ range (J + 1), 2 * ∫ t, g j t ∂ν := sum_le_sum atScale
    _ = 2 * ∫ t, ∑ j ∈ range (J + 1), g j t ∂ν := by
      rw [integral_finsetSum _ (fun j _ ↦ gi j), mul_sum]
    _ ≤ 2 * ∫ t, (2 / c) * F t ω ∂ν := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ gi j)) (hint.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht
      exact (dyadic_charge J h c (F t ω) hh hc (hpos t ht)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul]; dsimp [ν]; ring

end SqrtDiffusion.November
