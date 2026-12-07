import SqrtDiffusion.Diffusion.BrownianFiniteField
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals

/-! # Pure algebra of finite predictable refinement

The common grid is the sorted union. The general refinement identities also permit
repeated fine nodes and additional nodes outside the original schedule.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal

variable {ι H : Type*} [Fintype ι] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- The common grid is actually the sorted union of the two finite node sets. -/
theorem exists_brownianCommonRefinement {N M : ℕ}
    (times : Fin (N + 1) → Icc a b)
    (otherTimes : Fin (M + 1) → Icc a b) :
    ∃ R : ℕ, ∃ fine : Fin (R + 1) → Icc a b,
      StrictMono fine ∧
      Set.range fine = Set.range times ∪ Set.range otherTimes := by
  classical
  let s := Finset.univ.image times ∪ Finset.univ.image otherTimes
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨times 0, by simp [s]⟩
  have hcard : s.card = s.card - 1 + 1 := by omega
  refine ⟨s.card - 1, s.orderEmbOfFin hcard, (s.orderEmbOfFin hcard).strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp [s]

/-- A fine cell cannot cross a node which occurs in the fine array. -/
private theorem fine_succ_le_of_mem_range {M : ℕ}
    (fine : Fin (M + 1) → Icc a b) (hfine : Monotone fine)
    (x : Icc a b) (hx : x ∈ Set.range fine) (j : Fin M)
    (hj : fine j.castSucc < x) : fine j.succ ≤ x := by
  obtain ⟨k, rfl⟩ := hx
  have hindex : j.castSucc < k := by
    by_contra h
    exact (not_lt_of_ge (hfine (le_of_not_gt h))) hj
  exact hfine (show j.succ ≤ k by change j.val + 1 ≤ k.val; exact hindex)

private theorem exists_fine_cell {M : ℕ}
    (fine : Fin (M + 1) → Icc a b) (u : ℝ)
    (hfirst : (fine 0).val ≤ u) (hlast : u < (fine (Fin.last M)).val) :
    ∃ j : Fin M, (fine j.castSucc).val ≤ u ∧ u < (fine j.succ).val := by
  by_contra! h
  have hall : ∀ k, (fine k).val ≤ u := by
    intro k
    refine Fin.induction hfirst ?_ k
    intro j hj
    exact h j hj
  exact (not_lt_of_ge (hall (Fin.last M))) hlast

private theorem old_field_constant_on_fine_cell {N M : ℕ}
    (times : Fin (N + 1) → Icc a b) (theta : Fin N → Ω → E)
    (fine : Fin (M + 1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine)
    (j : Fin M) (u : ℝ)
    (hu : (fine j.castSucc).val ≤ u ∧ u < (fine j.succ).val) (ω : Ω) :
    brownianPredictableField times theta (fine j.castSucc).val ω =
      brownianPredictableField times theta u ω := by
  classical
  unfold brownianPredictableField
  apply Finset.sum_congr rfl
  intro i _
  have hiff : ((times i.castSucc).val ≤ (fine j.castSucc).val ∧
      (fine j.castSucc).val < (times i.succ).val) ↔
      ((times i.castSucc).val ≤ u ∧ u < (times i.succ).val) := by
    constructor
    · intro hi
      refine ⟨hi.1.trans hu.1, ?_⟩
      exact hu.2.trans_le (fine_succ_le_of_mem_range fine hfine (times i.succ)
        (hcover ⟨i.succ, rfl⟩) j hi.2)
    · intro hi
      refine ⟨?_, hu.1.trans_lt hi.2⟩
      by_contra hn
      have hn' : fine j.castSucc < times i.castSucc := lt_of_not_ge hn
      have hh := fine_succ_le_of_mem_range fine hfine (times i.castSucc)
        (hcover ⟨i.castSucc, rfl⟩) j hn'
      exact (not_lt_of_ge hi.1) (hu.2.trans_le hh)
  simp only [hiff]

/-- Any monotone refinement containing all old nodes represents the same field. -/
theorem brownianPredictableField_refinement {N M : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (fine : Fin (M + 1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    brownianPredictableField fine
      (brownianRefinedCoefficients times theta fine) =
    brownianPredictableField times theta := by
  classical
  funext u ω
  by_cases hu : ∃ j : Fin M, (fine j.castSucc).val ≤ u ∧ u < (fine j.succ).val
  · obtain ⟨j, hj⟩ := hu
    rw [brownianPredictableField_eq_cell fine hfine _ j u hj]
    exact old_field_constant_on_fine_cell times theta fine hfine hcover j u hj ω
  · have hold : ∀ i : Fin N, ¬((times i.castSucc).val ≤ u ∧ u < (times i.succ).val) := by
      intro i hi
      obtain ⟨p, hp⟩ := hcover ⟨0, rfl⟩
      obtain ⟨q, hq⟩ := hcover ⟨Fin.last N, rfl⟩
      apply hu
      apply exists_fine_cell fine u
      · exact (show (fine 0).val ≤ (times 0).val by
          have hh : (fine 0).val ≤ (fine p).val := hfine (Fin.zero_le p)
          simpa only [hp] using hh).trans
          ((show (times 0).val ≤ (times i.castSucc).val from
            htimes (Fin.zero_le i.castSucc)).trans hi.1)
      · exact hi.2.trans_le ((show (times i.succ).val ≤ (times (Fin.last N)).val from
          htimes (Fin.le_last i.succ)).trans
          (show (times (Fin.last N)).val ≤ (fine (Fin.last M)).val by
            have hh : (fine q).val ≤ (fine (Fin.last M)).val := hfine (Fin.le_last q)
            simpa only [hq] using hh))
    have hzero : brownianPredictableField times theta u ω = 0 := by
      simp [brownianPredictableField, hold]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hj => hu ⟨j, hj⟩)

/-- Adapter of Mathlib's finite-interval telescoping to all adjacent finite cells. -/
private theorem sum_fin_adjacent_sub {G : Type*} [AddCommGroup G] {M : ℕ}
    (F : Fin (M + 1) → G) :
    (∑ j : Fin M, (F j.succ - F j.castSucc)) = F (Fin.last M) - F 0 := by
  cases M with
  | zero => simp
  | succ M =>
    have hiic : Finset.Iic (Fin.last M) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Fin.le_last j
    simpa only [hiic, Fin.succ_last] using Fin.sum_Iic_sub (Fin.last M) F

/-- Clipping a node to one old cell turns its selected fine increments into a
single telescoping difference, including empty cells and repeated fine nodes. -/
private theorem sum_fine_cell_increments {G : Type*} [AddCommGroup G] {M : ℕ}
    (fine : Fin (M + 1) → Icc a b) (hfine : Monotone fine)
    (s t : Icc a b) (hst : s ≤ t)
    (hs : s ∈ Set.range fine) (ht : t ∈ Set.range fine)
    (B : Icc a b → G) :
    (∑ j : Fin M,
      if s ≤ fine j.castSucc ∧ fine j.castSucc < t
      then B (fine j.succ) - B (fine j.castSucc) else 0) = B t - B s := by
  classical
  let clip : Icc a b → Icc a b := fun x => max s (min t x)
  have clip_below (x : Icc a b) (hx : x ≤ s) : clip x = s := by
    exact max_eq_left ((min_le_right t x).trans hx)
  have clip_above (x : Icc a b) (hx : t ≤ x) : clip x = t := by
    dsimp [clip]
    rw [min_eq_left hx, max_eq_right hst]
  have clip_inside (x : Icc a b) (hx : s ≤ x ∧ x ≤ t) : clip x = x := by
    dsimp [clip]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hstep (j : Fin M) :
      (if s ≤ fine j.castSucc ∧ fine j.castSucc < t
        then B (fine j.succ) - B (fine j.castSucc) else 0) =
      B (clip (fine j.succ)) - B (clip (fine j.castSucc)) := by
    have hj : fine j.castSucc ≤ fine j.succ := hfine (by exact Nat.le_succ _)
    by_cases hleft : s ≤ fine j.castSucc
    · by_cases hright : fine j.castSucc < t
      · rw [ite_eq_left ⟨hleft, hright⟩,
          clip_inside _ ⟨hleft, hright.le⟩,
          clip_inside _ ⟨hleft.trans hj, fine_succ_le_of_mem_range fine hfine t ht j hright⟩]
      · have hh : t ≤ fine j.castSucc := le_of_not_gt hright
        rw [ite_eq_right (by simp [hright]), clip_above _ hh, clip_above _ (hh.trans hj), sub_self]
    · have hh : fine j.castSucc < s := lt_of_not_ge hleft
      rw [ite_eq_right (by simp [hleft]), clip_below _ hh.le,
        clip_below _ (fine_succ_le_of_mem_range fine hfine s hs j hh), sub_self]
  have hfirst : fine 0 ≤ s := by
    obtain ⟨k, rfl⟩ := hs
    exact hfine (Fin.zero_le k)
  have hlast : t ≤ fine (Fin.last M) := by
    obtain ⟨k, rfl⟩ := ht
    exact hfine (Fin.le_last k)
  simp_rw [hstep]
  rw [sum_fin_adjacent_sub (fun k => B (clip (fine k))),
    clip_below _ hfirst, clip_above _ hlast]

/-- Pathwise telescoping, retaining every original ordinal and all repetitions. -/
theorem brownianPredictableSum_refinement {N M : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (fine : Fin (M + 1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    brownianPredictableSum fine
      (brownianRefinedCoefficients times theta fine) (Fin.last M) =
    brownianPredictableSum times theta (Fin.last N) := by
  classical
  funext ω
  simp only [brownianPredictableSum, brownianScalarPrefix, Fin.val_last]
  simp only [Fin.is_lt, Finset.filter_true]
  simp only [brownianPredictableIncrement, brownianRefinedCoefficients,
    brownianPredictableField, sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := sum_fine_cell_increments fine hfine (times i.castSucc) (times i.succ)
    (htimes (show i.castSucc ≤ i.succ by exact Nat.le_succ _))
    (hcover ⟨i.castSucc, rfl⟩) (hcover ⟨i.succ, rfl⟩)
    (fun t => ⟪theta i ω, brownianValue t ω⟫)
  simp only [brownianIncrement, inner_sub_right]
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : (times i.castSucc).val ≤ (fine j.castSucc).val ∧
      (fine j.castSucc).val < (times i.succ).val
  · have hij' : times i.castSucc ≤ fine j.castSucc ∧ fine j.castSucc < times i.succ := hij
    simp only [ite_eq_left hij, ite_eq_left hij']
  · have hij' : ¬(times i.castSucc ≤ fine j.castSucc ∧ fine j.castSucc < times i.succ) := hij
    simp only [ite_eq_right hij, ite_eq_right hij', inner_zero_left, sub_self]

end SqrtDiffusion.Diffusion
