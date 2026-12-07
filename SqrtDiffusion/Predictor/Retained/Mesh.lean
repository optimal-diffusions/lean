import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The retained geometric mesh of `sec:picard-details`

The retained (approximate-score) Picard construction uses the geometric subdivision

`ι_max = ⌈log₂(h/τ₀)⌉`,  `τ_ι = τ₀ (h/τ₀)^{ι/ι_max}`,  `I_ι = [s+τ_ι, s+τ_{ι+1}]`

of `[s+τ₀, s+h]`, with the startup interval `[s, s+τ₀]`, `0 < τ₀ ≤ h/2`.
This is distinct from the direct dyadic mesh of `Predictor/Mesh.lean`.
All statements here are elementary real-variable facts: ordering, the ratio window
`[√2, 2]`, width comparability `τ_{ι+1} - τ_ι ≍ τ_ι`, coverage, and the count of subintervals.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-- `ι_max = ⌈log₂ (h/τ₀)⌉`. -/
def retainedIotaMax (τ₀ h : ℝ) : ℕ := ⌈Real.logb 2 (h / τ₀)⌉₊

/-- `τ_ι = τ₀ (h/τ₀)^{ι/ι_max}`. -/
def retainedTau (τ₀ h : ℝ) (ι : ℕ) : ℝ :=
  τ₀ * (h / τ₀) ^ ((ι : ℝ) / retainedIotaMax τ₀ h)

/-- The common ratio `τ_{ι+1}/τ_ι = (h/τ₀)^{1/ι_max}`. -/
def retainedMeshRatio (τ₀ h : ℝ) : ℝ := (h / τ₀) ^ ((1 : ℝ) / retainedIotaMax τ₀ h)

/-- The `ι_max + 1` breakpoints `s + τ_ι`. -/
def retainedEndpoint (s τ₀ h : ℝ) (i : Fin (retainedIotaMax τ₀ h + 1)) : ℝ :=
  s + retainedTau τ₀ h i

/-- The closed interpolation subinterval `I_ι = [s+τ_ι, s+τ_{ι+1}]`. -/
def retainedInterval (s τ₀ h : ℝ) (i : Fin (retainedIotaMax τ₀ h)) : Set ℝ :=
  Icc (retainedEndpoint s τ₀ h i.castSucc) (retainedEndpoint s τ₀ h i.succ)

/-- The startup interval `[s, s+τ₀]`, on which the Euler trajectory is kept. -/
def retainedStartupInterval (s τ₀ : ℝ) : Set ℝ := Icc s (s + τ₀)

section Parameters

variable {τ₀ h : ℝ}

theorem retained_one_le_logb (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    1 ≤ Real.logb 2 (h / τ₀) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos (by linarith) hτ)]
  rw [Real.rpow_one, le_div_iff₀ hτ]
  linarith

theorem retainedIotaMax_pos (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) : 0 < retainedIotaMax τ₀ h := by
  unfold retainedIotaMax
  rw [Nat.ceil_pos]
  linarith [retained_one_le_logb hτ hh]

theorem logb_le_retainedIotaMax : Real.logb 2 (h / τ₀) ≤ retainedIotaMax τ₀ h :=
  Nat.le_ceil _

theorem retainedIotaMax_lt (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    (retainedIotaMax τ₀ h : ℝ) < Real.logb 2 (h / τ₀) + 1 :=
  Nat.ceil_lt_add_one (by linarith [retained_one_le_logb hτ hh])

/-- The number of interpolation subintervals is `O(log(h/τ₀))`, with explicit constant `2`. -/
theorem retainedIotaMax_le_two_logb (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    (retainedIotaMax τ₀ h : ℝ) ≤ 2 * Real.logb 2 (h / τ₀) := by
  have := retainedIotaMax_lt hτ hh
  have := retained_one_le_logb hτ hh
  linarith

theorem retainedIotaMax_cast_pos (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    (0 : ℝ) < retainedIotaMax τ₀ h := by exact_mod_cast retainedIotaMax_pos hτ hh

theorem retainedMeshRatio_eq (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    retainedMeshRatio τ₀ h =
      (2 : ℝ) ^ (Real.logb 2 (h / τ₀) / retainedIotaMax τ₀ h) := by
  have hR : 0 < h / τ₀ := div_pos (by linarith) hτ
  unfold retainedMeshRatio
  conv_lhs => rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hR]
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- The ratios `τ_{ι+1}/τ_ι` lie between `√2` and `2`. -/
theorem retainedMeshRatio_le_two (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    retainedMeshRatio τ₀ h ≤ 2 := by
  rw [retainedMeshRatio_eq hτ hh]
  have hm := retainedIotaMax_cast_pos hτ hh
  have : Real.logb 2 (h / τ₀) / retainedIotaMax τ₀ h ≤ 1 := by
    rw [div_le_one hm]; exact logb_le_retainedIotaMax
  calc (2 : ℝ) ^ (Real.logb 2 (h / τ₀) / retainedIotaMax τ₀ h) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) this
    _ = 2 := Real.rpow_one 2

theorem sqrt_two_le_retainedMeshRatio (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    Real.sqrt 2 ≤ retainedMeshRatio τ₀ h := by
  rw [retainedMeshRatio_eq hτ hh]
  have hm := retainedIotaMax_cast_pos hτ hh
  have h1 := retainedIotaMax_lt hτ hh
  have h2 := retained_one_le_logb hτ hh
  have : (1 : ℝ) / 2 ≤ Real.logb 2 (h / τ₀) / retainedIotaMax τ₀ h := by
    rw [le_div_iff₀ hm]; linarith
  rw [Real.sqrt_eq_rpow, one_div]
  calc (2 : ℝ) ^ (2⁻¹ : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (h / τ₀) / retainedIotaMax τ₀ h) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using this)
    _ = _ := rfl

/-- The ratio window of the manuscript. -/
theorem retainedMeshRatio_mem (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    Real.sqrt 2 ≤ retainedMeshRatio τ₀ h ∧ retainedMeshRatio τ₀ h ≤ 2 :=
  ⟨sqrt_two_le_retainedMeshRatio hτ hh, retainedMeshRatio_le_two hτ hh⟩

theorem seven_fifths_le_retainedMeshRatio (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    (7 / 5 : ℝ) ≤ retainedMeshRatio τ₀ h :=
  ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)).trans (sqrt_two_le_retainedMeshRatio hτ hh)

theorem retainedTau_zero (τ₀ h : ℝ) : retainedTau τ₀ h 0 = τ₀ := by
  simp [retainedTau]

theorem retainedTau_last (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    retainedTau τ₀ h (retainedIotaMax τ₀ h) = h := by
  have hm := retainedIotaMax_cast_pos hτ hh
  unfold retainedTau
  rw [div_self hm.ne', Real.rpow_one]
  field_simp

theorem retainedTau_succ (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) :
    retainedTau τ₀ h (ι + 1) = retainedMeshRatio τ₀ h * retainedTau τ₀ h ι := by
  have hR : 0 < h / τ₀ := div_pos (by linarith) hτ
  unfold retainedTau retainedMeshRatio
  rw [show (((ι + 1 : ℕ) : ℝ) / retainedIotaMax τ₀ h) =
      (ι : ℝ) / retainedIotaMax τ₀ h + (1 : ℝ) / retainedIotaMax τ₀ h by push_cast; ring,
    Real.rpow_add hR]
  ring

theorem retainedTau_pos (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) : 0 < retainedTau τ₀ h ι := by
  unfold retainedTau
  have hR : 0 < h / τ₀ := div_pos (by linarith) hτ
  positivity

theorem one_lt_retainedMeshRatio (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    1 < retainedMeshRatio τ₀ h := by
  linarith [seven_fifths_le_retainedMeshRatio hτ hh]

theorem retainedTau_strictMono (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    StrictMono (retainedTau τ₀ h) := by
  refine strictMono_nat_of_lt_succ fun ι => ?_
  rw [retainedTau_succ hτ hh]
  have := retainedTau_pos hτ hh ι
  have := one_lt_retainedMeshRatio hτ hh
  nlinarith

/-- The ratio window in the form of the manuscript: `√2 τ_ι ≤ τ_{ι+1} ≤ 2 τ_ι`. -/
theorem retainedTau_ratio_mem (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) :
    Real.sqrt 2 * retainedTau τ₀ h ι ≤ retainedTau τ₀ h (ι + 1) ∧
      retainedTau τ₀ h (ι + 1) ≤ 2 * retainedTau τ₀ h ι := by
  rw [retainedTau_succ hτ hh]
  have := retainedTau_pos hτ hh ι
  exact ⟨mul_le_mul_of_nonneg_right (sqrt_two_le_retainedMeshRatio hτ hh) this.le,
    mul_le_mul_of_nonneg_right (retainedMeshRatio_le_two hτ hh) this.le⟩

/-- Growth: `τ_{ι+1} ≤ 2 τ_ι`. -/
theorem retainedTau_succ_le (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) :
    retainedTau τ₀ h (ι + 1) ≤ 2 * retainedTau τ₀ h ι := by
  rw [retainedTau_succ hτ hh]
  exact mul_le_mul_of_nonneg_right (retainedMeshRatio_le_two hτ hh)
    (retainedTau_pos hτ hh ι).le

/-- Width comparability from below: `(2/5) τ_ι ≤ τ_{ι+1} - τ_ι` (`√2 - 1 ≥ 2/5`). -/
theorem two_fifths_retainedTau_le_width (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) :
    (2 / 5) * retainedTau τ₀ h ι ≤ retainedTau τ₀ h (ι + 1) - retainedTau τ₀ h ι := by
  rw [retainedTau_succ hτ hh]
  have := retainedTau_pos hτ hh ι
  have := seven_fifths_le_retainedMeshRatio hτ hh
  nlinarith

/-- Width comparability from above: `τ_{ι+1} - τ_ι ≤ τ_ι`. -/
theorem retainedTau_width_le (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (ι : ℕ) :
    retainedTau τ₀ h (ι + 1) - retainedTau τ₀ h ι ≤ retainedTau τ₀ h ι := by
  linarith [retainedTau_succ_le hτ hh ι]

theorem retainedTau_le (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) {ι : ℕ}
    (hι : ι ≤ retainedIotaMax τ₀ h) : retainedTau τ₀ h ι ≤ h := by
  calc retainedTau τ₀ h ι ≤ retainedTau τ₀ h (retainedIotaMax τ₀ h) :=
        (retainedTau_strictMono hτ hh).monotone hι
    _ = h := retainedTau_last hτ hh

end Parameters

section Endpoints

variable {s τ₀ h : ℝ}

theorem retainedEndpoint_strictMono (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    StrictMono (retainedEndpoint s τ₀ h) := by
  intro i j hij
  unfold retainedEndpoint
  have := retainedTau_strictMono hτ hh (show (i : ℕ) < j by exact hij)
  linarith

@[simp] theorem retainedEndpoint_zero (s τ₀ h : ℝ) :
    retainedEndpoint s τ₀ h 0 = s + τ₀ := by
  simp [retainedEndpoint, retainedTau_zero]

theorem retainedEndpoint_last (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    retainedEndpoint s τ₀ h (Fin.last _) = s + h := by
  simp [retainedEndpoint, retainedTau_last hτ hh]

theorem retainedEndpoint_castSucc (s τ₀ h : ℝ) (i : Fin (retainedIotaMax τ₀ h)) :
    retainedEndpoint s τ₀ h i.castSucc = s + retainedTau τ₀ h i := by
  simp [retainedEndpoint]

theorem retainedEndpoint_succ (s τ₀ h : ℝ) (i : Fin (retainedIotaMax τ₀ h)) :
    retainedEndpoint s τ₀ h i.succ = s + retainedTau τ₀ h ((i : ℕ) + 1) := by
  simp [retainedEndpoint]

theorem retainedEndpoint_lt (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (i : Fin (retainedIotaMax τ₀ h)) :
    retainedEndpoint s τ₀ h i.castSucc < retainedEndpoint s τ₀ h i.succ :=
  retainedEndpoint_strictMono hτ hh (Fin.castSucc_lt_succ)

theorem s_lt_retainedEndpoint (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (i : Fin (retainedIotaMax τ₀ h + 1)) :
    s < retainedEndpoint s τ₀ h i := by
  unfold retainedEndpoint
  linarith [retainedTau_pos hτ hh i]

/-- Consecutive subintervals share their common breakpoint. -/
theorem retainedEndpoint_shared (s τ₀ h : ℝ) {i j : Fin (retainedIotaMax τ₀ h)}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    retainedEndpoint s τ₀ h i.succ = retainedEndpoint s τ₀ h j.castSucc := by
  simp only [retainedEndpoint, Fin.val_succ, Fin.val_castSucc, hij]

/-- Width of `I_ι`: `τ_{ι+1} - τ_ι ≤ τ_ι ≤ 2 (τ_{ι+1} - τ_ι)/... `; here the two comparisons used. -/
theorem retainedWidth_le (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (i : Fin (retainedIotaMax τ₀ h)) :
    retainedEndpoint s τ₀ h i.succ - retainedEndpoint s τ₀ h i.castSucc ≤
      retainedEndpoint s τ₀ h i.castSucc - s := by
  rw [retainedEndpoint_castSucc, retainedEndpoint_succ]
  linarith [retainedTau_width_le hτ hh i]

theorem two_fifths_retainedWidth (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (i : Fin (retainedIotaMax τ₀ h)) :
    (2 / 5) * (retainedEndpoint s τ₀ h i.castSucc - s) ≤
      retainedEndpoint s τ₀ h i.succ - retainedEndpoint s τ₀ h i.castSucc := by
  rw [retainedEndpoint_castSucc, retainedEndpoint_succ]
  linarith [two_fifths_retainedTau_le_width hτ hh i]

theorem retainedEndpoint_succ_sub_le (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) (i : Fin (retainedIotaMax τ₀ h)) :
    retainedEndpoint s τ₀ h i.succ - s ≤ 2 * (retainedEndpoint s τ₀ h i.castSucc - s) := by
  rw [retainedEndpoint_castSucc, retainedEndpoint_succ]
  linarith [retainedTau_succ_le hτ hh i]

end Endpoints

/-! ### Generic chains of closed intervals -/

section Chain

variable {M : ℕ}

/-- Every point of `[y₀, y_M]` lies in one of the closed subintervals of a monotone chain. -/
theorem retained_exists_mem_chain_interval (hM : 0 < M) {y : Fin (M + 1) → ℝ} (hy : Monotone y) {u : ℝ}
    (hu : u ∈ Icc (y 0) (y (Fin.last M))) :
    ∃ i : Fin M, u ∈ Icc (y i.castSucc) (y i.succ) := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter fun k => y k.castSucc ≤ u
  have hS : S.Nonempty := ⟨⟨0, hM⟩, by simp [S, hu.1]⟩
  obtain ⟨i, hiS, himax⟩ : ∃ i ∈ S, ∀ k ∈ S, k ≤ i :=
    ⟨S.max' hS, S.max'_mem hS, fun k hk => S.le_max' k hk⟩
  have hi : y i.castSucc ≤ u := by simpa [S] using hiS
  refine ⟨i, hi, ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  by_cases hlast : (i : ℕ) + 1 = M
  · have : i.succ = Fin.last M := by ext; simp [hlast]
    rw [this] at hlt
    exact absurd hu.2 (not_le.mpr hlt)
  · have hj : (i : ℕ) + 1 < M := by have := i.isLt; omega
    have hjS : (⟨(i : ℕ) + 1, hj⟩ : Fin M) ∈ S := by
      have : (⟨(i : ℕ) + 1, hj⟩ : Fin M).castSucc = i.succ := by ext; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, this]
      exact (hy (le_refl _)).trans_lt hlt |>.le
    have := himax _ hjS
    have h2 : (i : ℕ) + 1 ≤ i := this
    omega

theorem retained_iUnion_chain_interval (hM : 0 < M) {y : Fin (M + 1) → ℝ} (hy : Monotone y) :
    (⋃ i : Fin M, Icc (y i.castSucc) (y i.succ)) = Icc (y 0) (y (Fin.last M)) := by
  apply Subset.antisymm
  · intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact ⟨(hy (Fin.zero_le _)).trans hi.1, hi.2.trans (hy (Fin.le_last _))⟩
  · intro u hu
    obtain ⟨i, hi⟩ := retained_exists_mem_chain_interval hM hy hu
    exact mem_iUnion.mpr ⟨i, hi⟩

/-- Distinct subintervals of a strictly increasing chain have disjoint interiors. -/
theorem retained_chain_interior_disjoint {y : Fin (M + 1) → ℝ} (hy : Monotone y) {i j : Fin M}
    (hij : i ≠ j) :
    Disjoint (Ioo (y i.castSucc) (y i.succ)) (Ioo (y j.castSucc) (y j.succ)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have : y i.succ ≤ y j.castSucc := hy (by exact h)
    exact (not_lt_of_ge this) (lt_trans hxj.1 hxi.2)
  · refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have : y j.succ ≤ y i.castSucc := hy (by exact h)
    exact (not_lt_of_ge this) (lt_trans hxi.1 hxj.2)

end Chain

section Cover

variable {s τ₀ h : ℝ}

/-- The subintervals `I_ι` cover `[s+τ₀, s+h]`. -/
theorem iUnion_retainedInterval (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    (⋃ i : Fin (retainedIotaMax τ₀ h), retainedInterval s τ₀ h i) = Icc (s + τ₀) (s + h) := by
  have := retained_iUnion_chain_interval (retainedIotaMax_pos hτ hh)
    (retainedEndpoint_strictMono (s := s) hτ hh).monotone
  simpa [retainedInterval, retainedEndpoint_last hτ hh] using this

/-- Startup interval and subintervals together cover the whole step. -/
theorem retainedStartupInterval_union (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    retainedStartupInterval s τ₀ ∪ (⋃ i : Fin (retainedIotaMax τ₀ h), retainedInterval s τ₀ h i) =
      Icc s (s + h) := by
  rw [iUnion_retainedInterval hτ hh, retainedStartupInterval]
  exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)

theorem retainedInterval_interior_disjoint (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h)
    {i j : Fin (retainedIotaMax τ₀ h)} (hij : i ≠ j) :
    Disjoint (interior (retainedInterval s τ₀ h i)) (interior (retainedInterval s τ₀ h j)) := by
  simpa only [retainedInterval, interior_Icc] using
    retained_chain_interior_disjoint (retainedEndpoint_strictMono (s := s) hτ hh).monotone hij

/-- Adjacent subintervals meet exactly at their shared breakpoint. -/
theorem retainedInterval_inter_adjacent (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h)
    {i j : Fin (retainedIotaMax τ₀ h)} (hij : (j : ℕ) = (i : ℕ) + 1) :
    retainedInterval s τ₀ h i ∩ retainedInterval s τ₀ h j =
      {retainedEndpoint s τ₀ h i.succ} := by
  have hmono := (retainedEndpoint_strictMono (s := s) hτ hh).monotone
  unfold retainedInterval
  rw [← retainedEndpoint_shared s τ₀ h hij]
  exact Icc_inter_Icc_eq_singleton (hmono (by exact Nat.le_succ _))
    (by rw [retainedEndpoint_shared s τ₀ h hij]; exact hmono (by exact Nat.le_succ _))

end Cover

end SqrtDiffusion.Predictor
