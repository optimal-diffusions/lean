import SqrtDiffusion.Diffusion.BrownianFiniteField

/-! Exact finite-field integrals on arbitrary deterministic closed intervals.
No probabilistic, coefficient-bound, or endpoint-coverage hypotheses are used. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Literal half-open cells integrate to their clipped lengths, including empty
and repeated cells and intervals lying partly outside the original support. -/
theorem integral_brownianPredictableField_clipped
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → E)
    (u v : ℝ) (ω : Ω) :
    (∫ t in Icc u v, brownianPredictableField times theta t ω) =
      ∑ j : Fin N, max (min (times j.succ).val v - max (times j.castSucc).val u) 0 • theta j ω := by
  classical
  rw [integral_Icc_eq_integral_Ico]
  have hf : (fun t => brownianPredictableField times theta t ω) =
      fun t => ∑ j : Fin N, (Ico (times j.castSucc).val (times j.succ).val).indicator
        (fun _ : ℝ => theta j ω) t := by
    funext t
    simp only [brownianPredictableField, Set.indicator, mem_Ico]
  rw [hf, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, Ico_inter_Ico,
      ← measureReal_def, Real.volume_real_Ico]
  · intro j _
    exact (integrable_const (theta j ω)).indicator measurableSet_Ico

/-- At an original node the clipped integral is the literal preceding-cell
weighted sum. The grid need not start at the carrier's left endpoint. -/
theorem integral_brownianPredictableField_prefix
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (k : Fin (N+1)) (ω : Ω) :
    (∫ t in Icc a (times k).val, brownianPredictableField times theta t ω) =
      ∑ j : Fin N, if j.val < k.val then
        ((times j.succ).val - (times j.castSucc).val) • theta j ω else 0 := by
  classical
  rw [integral_brownianPredictableField_clipped]
  apply Finset.sum_congr rfl
  intro j _
  rw [max_eq_left (times j.castSucc).property.1]
  by_cases hj : j.val < k.val
  · have hright : (times j.succ).val ≤ (times k).val := htimes (by exact hj)
    have hcell : (times j.castSucc).val ≤ (times j.succ).val := htimes (by exact Nat.le_succ _)
    rw [ite_eq_left hj, min_eq_left hright, max_eq_left (sub_nonneg.mpr hcell)]
  · have hleft : (times k).val ≤ (times j.castSucc).val := htimes (by exact Nat.le_of_not_gt hj)
    have hmin : min (times j.succ).val (times k).val ≤ (times j.castSucc).val :=
      (min_le_right _ _).trans hleft
    rw [ite_eq_right hj, max_eq_right (sub_nonpos.mpr hmin), zero_smul]

end SqrtDiffusion.Diffusion
