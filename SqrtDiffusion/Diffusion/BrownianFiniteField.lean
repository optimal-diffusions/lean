import SqrtDiffusion.Diffusion.BrownianPredictableFiniteSum

/-! # Literal half-open finite predictable fields

Finite deterministic nodes may repeat and need not span the entire carrier interval.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal

variable {ι H : Type*} [Fintype ι] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- Literal half-open elementary field, extended by zero in real time. -/
def brownianPredictableField {N : ℕ}
    (times : Fin (N + 1) → Icc a b)
    (theta : Fin N → Ω → E) (u : ℝ) (ω : Ω) : E :=
  ∑ j : Fin N,
    if (times j.castSucc).val ≤ u ∧ u < (times j.succ).val
    then theta j ω else 0

/-- Copy the old field at each refined left node. -/
def brownianRefinedCoefficients {N M : ℕ}
    (times : Fin (N + 1) → Icc a b)
    (theta : Fin N → Ω → E)
    (fine : Fin (M + 1) → Icc a b) : Fin M → Ω → E :=
  fun j => brownianPredictableField times theta (fine j.castSucc).val

/-- Distinct chronological half-open cells cannot contain the same real time. -/
theorem brownianPredictableCell_unique {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (i j : Fin N) (u : ℝ)
    (hi : (times i.castSucc).val ≤ u ∧ u < (times i.succ).val)
    (hj : (times j.castSucc).val ≤ u ∧ u < (times j.succ).val) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    have ht : (times i.succ).val ≤ (times j.castSucc).val := htimes hij'
    exact (not_lt_of_ge (ht.trans hj.1)) hi.2
  · have hji' : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact hji
    have ht : (times j.succ).val ≤ (times i.castSucc).val := htimes hji'
    exact (not_lt_of_ge (ht.trans hi.1)) hj.2

/-- With no active cell, the literal field is zero. -/
theorem brownianPredictableField_eq_zero {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (theta : Fin N → Ω → E) (u : ℝ)
    (h : ∀ j : Fin N, ¬ ((times j.castSucc).val ≤ u ∧ u < (times j.succ).val))
    (ω : Ω) : brownianPredictableField times theta u ω = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (h j)

/-- There is at most one active original cell at any real time. -/
theorem brownianPredictableField_eq_cell {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (j : Fin N) (u : ℝ)
    (hu : (times j.castSucc).val ≤ u ∧ u < (times j.succ).val)
    (ω : Ω) :
    brownianPredictableField times theta u ω = theta j ω := by
  classical
  unfold brownianPredictableField
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left hu
  · intro i _ hij
    exact ite_eq_right (fun hi => hij (brownianPredictableCell_unique times htimes i j u hi hu))
  · simp

/-- Pointwise bounds are inherited with exactly the same constant. -/
theorem norm_brownianPredictableField_le {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ j ω, ‖theta j ω‖ ≤ K)
    (u : ℝ) (ω : Ω) :
    ‖brownianPredictableField times theta u ω‖ ≤ K := by
  classical
  by_cases h : ∃ j : Fin N, (times j.castSucc).val ≤ u ∧ u < (times j.succ).val
  · obtain ⟨j, hj⟩ := h
    rw [brownianPredictableField_eq_cell times htimes theta j u hj ω]
    exact hbound j ω
  · rw [brownianPredictableField_eq_zero times theta u (not_exists.mp h) ω, norm_zero]
    exact hK

/-- Coefficient subtraction is pointwise subtraction of the represented fields. -/
theorem brownianPredictableField_sub {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (theta eta : Fin N → Ω → E) :
    brownianPredictableField times (fun j ω => theta j ω - eta j ω) =
      fun u ω => brownianPredictableField times theta u ω -
        brownianPredictableField times eta u ω := by
  classical
  funext u ω
  unfold brownianPredictableField
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The field square is a sum of disjoint cell indicators. -/
theorem brownianPredictableField_norm_sq {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (u : ℝ) (ω : Ω) :
    ‖brownianPredictableField times theta u ω‖ ^ 2 =
      ∑ j : Fin N, (Ico (times j.castSucc).val (times j.succ).val).indicator
        (fun _ : ℝ => ‖theta j ω‖ ^ 2) u := by
  classical
  by_cases h : ∃ j : Fin N, (times j.castSucc).val ≤ u ∧ u < (times j.succ).val
  · obtain ⟨j, hj⟩ := h
    rw [brownianPredictableField_eq_cell times htimes theta j u hj ω,
      Finset.sum_eq_single j]
    · symm
      exact Set.indicator_of_mem
        (show u ∈ Ico (times j.castSucc).val (times j.succ).val from hj) _
    · intro i _ hij
      have hnot : u ∉ Ico (times i.castSucc).val (times i.succ).val :=
        fun hi => hij (brownianPredictableCell_unique times htimes i j u hi hj)
      exact Set.indicator_of_notMem hnot _
    · simp
  · rw [brownianPredictableField_eq_zero times theta u (not_exists.mp h) ω]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact Set.indicator_of_notMem
      (show u ∉ Ico (times j.castSucc).val (times j.succ).val from not_exists.mp h j) _

/-- Exact finite energy is the actual integral of the elementary field norm. -/
theorem brownianPredictableEnergy_eq_integral_field_sq {N : ℕ}
    (times : Fin (N + 1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (ω : Ω) :
    brownianPredictableEnergy times theta (Fin.last N) ω =
      ∫ u in Icc a b, ‖brownianPredictableField times theta u ω‖ ^ 2 := by
  classical
  have hsq : (fun u => ‖brownianPredictableField times theta u ω‖ ^ 2) =
      fun u => ∑ j : Fin N,
        (Ico (times j.castSucc).val (times j.succ).val).indicator
          (fun _ : ℝ => ‖theta j ω‖ ^ 2) u :=
    funext (fun u => brownianPredictableField_norm_sq times htimes theta u ω)
  rw [hsq, integral_finsetSum]
  · unfold brownianPredictableEnergy brownianScalarPrefix
    have hfilter : Finset.univ.filter (fun j : Fin N => j.val < (Fin.last N).val) =
        Finset.univ := by
      ext j
      simp
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ measurableSet_Ico]
    have hsub : Ico (times j.castSucc).val (times j.succ).val ⊆ Icc a b := by
      intro u hu
      exact ⟨(times j.castSucc).property.1.trans hu.1,
        hu.2.le.trans (times j.succ).property.2⟩
    rw [measureReal_def, Measure.restrict_eq_self volume hsub,
      ← measureReal_def, Real.volume_real_Ico_of_le
        (show (times j.castSucc).val ≤ (times j.succ).val from
          htimes (show j.castSucc ≤ j.succ from Nat.le_succ _))]
    change ‖theta j ω‖ ^ 2 * _ = _ * ‖theta j ω‖ ^ 2
    exact mul_comm _ _
  · intro j _
    exact (integrable_const (‖theta j ω‖ ^ 2)).indicator measurableSet_Ico

/-- Linear algebra on the original finite sum, before probability is used. -/
theorem brownianPredictableSum_sub {N : ℕ}
    (times : Fin (N + 1) → Icc a b)
    (theta eta : Fin N → Ω → E) (k : Fin (N + 1)) :
    brownianPredictableSum times (fun j ω => theta j ω - eta j ω) k =
      fun ω => brownianPredictableSum times theta k ω -
        brownianPredictableSum times eta k ω := by
  funext ω
  simp only [brownianPredictableSum, brownianScalarPrefix,
    brownianPredictableIncrement, inner_sub_left, Finset.sum_sub_distrib]

end SqrtDiffusion.Diffusion
