import SqrtDiffusion.Diffusion.CellInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Genuine clamped-cell integrals on the original uniform mesh -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ}

def cellClamp (a delta : ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  max (a+(i.val:ℝ)*delta) (min (a+((i.val:ℝ)+1)*delta) t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_cellClamp (a delta : ℝ) (i : Fin N) : Continuous (cellClamp a delta i) := by
  unfold cellClamp
  fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem cellClamp_of_le {a delta t : ℝ} (i : Fin N) (ht : t ≤ a+(i.val:ℝ)*delta) :
    cellClamp a delta i t = a+(i.val:ℝ)*delta :=
  max_eq_left ((min_le_right _ _).trans ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem cellClamp_of_ge {a delta t : ℝ} (hd : 0 ≤ delta) (i : Fin N)
    (ht : a+((i.val:ℝ)+1)*delta ≤ t) : cellClamp a delta i t = a+((i.val:ℝ)+1)*delta := by
  unfold cellClamp
  rw [min_eq_left ht,max_eq_right (by linarith)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem cellClamp_of_mem {a delta t : ℝ} (i : Fin N)
    (hl : a+(i.val:ℝ)*delta ≤ t) (hu : t ≤ a+((i.val:ℝ)+1)*delta) :
    cellClamp a delta i t = t := by simp [cellClamp,min_eq_right hu,max_eq_right hl]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem delta_mul_cellWeight {a delta t : ℝ} (hd : 0 < delta) (i : Fin N) :
    delta*cellWeight a delta i t = cellClamp a delta i t-(a+(i.val:ℝ)*delta) := by
  by_cases hl : t ≤ a+(i.val:ℝ)*delta
  · rw [cellWeight_of_le hd i hl,cellClamp_of_le i hl]
    ring
  · by_cases hu : a+((i.val:ℝ)+1)*delta ≤ t
    · rw [cellWeight_of_ge hd i hu,cellClamp_of_ge hd.le i hu]
      ring
    · rw [cellWeight_of_mem hd i (le_of_not_ge hl) (le_of_not_ge hu),
        cellClamp_of_mem i (le_of_not_ge hl) (le_of_not_ge hu)]
      field_simp

/-- The constant-drift ramp is a genuine interval integral of the same cell. -/
theorem cellWeight_smul_eq_integral {a delta t : ℝ} (hd : 0 < delta) (i : Fin N) (v : E) :
    (delta*cellWeight a delta i t) • v =
      ∫ _u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, v := by
  rw [intervalIntegral.integral_const,delta_mul_cellWeight hd]

omit [CompleteSpace E] in
/-- The partial full-cell integrals telescope on the original uniform grid. -/
theorem cellPartialSum_integral [CompleteSpace E] {a delta : ℝ} {g : ℝ → E} (hg : Continuous g)
    (k : Fin (N+1)) :
    cellPartialSum (fun i => ∫ u in (a+(i.val:ℝ)*delta)..(a+((i.val:ℝ)+1)*delta), g u) k =
      ∫ u in a..(a+(k.val:ℝ)*delta), g u := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [cellPartialSum_succ,ih]
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) a (a+(i.val:ℝ)*delta))
      (hg.intervalIntegrable (μ := volume) (a+(i.val:ℝ)*delta) (a+((i.val:ℝ)+1)*delta))
    simpa only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using he

def cellIntegralSum (a delta : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  ∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, g u

/-- Actual continuity of every primitive is established before summing. -/
theorem continuous_cellIntegralSum (a delta : ℝ) {g : ℝ → E} (hg : Continuous g) :
    Continuous (cellIntegralSum (N := N) a delta g) := by
  apply continuous_finsetSum
  intro i _
  exact (intervalIntegral.differentiable_integral_of_continuous hg).continuous.comp
    (continuous_cellClamp a delta i)

/-- Finite additivity covers partial cells and the actual right endpoint. -/
theorem cellIntegralSum_eq {a delta t : ℝ} (hd : 0 < delta) (hN : 0 < N)
    {g : ℝ → E} (hg : Continuous g) (ht : t ∈ Icc a (a+(N:ℝ)*delta)) :
    cellIntegralSum (N := N) a delta g t = ∫ u in a..t, g u := by
  classical
  obtain ⟨k,hl,hu⟩ := exists_uniform_cell hd hN ht
  have he (i : Fin N) : (∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, g u) =
      (if i.val < k.val then ∫ u in (a+(i.val:ℝ)*delta)..(a+((i.val:ℝ)+1)*delta), g u else 0)+
      (if i = k then ∫ u in (a+(k.val:ℝ)*delta)..t, g u else 0) := by
    by_cases h : i.val < k.val
    · have hik : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
      have hi : i ≠ k := by intro e; subst i; omega
      rw [cellClamp_of_ge hd.le i (by nlinarith)]
      simp [h,hi]
    · by_cases hi : i = k
      · subst i
        rw [cellClamp_of_mem k hl hu]
        simp
      · have hik : (k.val:ℝ)+1 ≤ i.val := by
          exact_mod_cast (show k.val+1 ≤ i.val by have hn : i.val ≠ k.val := fun e => hi (Fin.ext e); omega)
        rw [cellClamp_of_le i (by nlinarith)]
        simp [h,hi]
  unfold cellIntegralSum
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hs : (∑ i : Fin N, if i.val < k.val then
      ∫ u in (a+(i.val:ℝ)*delta)..(a+((i.val:ℝ)+1)*delta), g u else 0) =
      cellPartialSum (fun i => ∫ u in (a+(i.val:ℝ)*delta)..(a+((i.val:ℝ)+1)*delta), g u) k.castSucc := by
    simp only [cellPartialSum,Finset.sum_filter,Fin.val_castSucc]
  rw [hs,cellPartialSum_integral hg]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _)

/-- Subtracting the genuine actual-drift integral gives the exact consistency sum. -/
theorem sum_cell_deviation_eq {a delta t : ℝ} (hd : 0 < delta) (F : Fin N → E)
    {g : ℝ → E} (hg : Continuous g) :
    (∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, F i-g u) =
      (∑ i : Fin N, (delta*cellWeight a delta i t) • F i)-cellIntegralSum (N := N) a delta g t := by
  unfold cellIntegralSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),← cellWeight_smul_eq_integral hd]

end SqrtDiffusion.Diffusion
