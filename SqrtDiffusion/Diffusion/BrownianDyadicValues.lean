import SqrtDiffusion.Diffusion.BrownianSeries
import SqrtDiffusion.Diffusion.BrownianTentAffine

/-! # Literal dyadic values of finite partial paths and the summable series

Every finite recurrence holds for all seeds. The infinite-series identification
explicitly retains summability in the continuous-path space.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open Set Filter MeasureTheory
open scoped BigOperators Topology

def levelValue (n : ℕ) (ω : Seed) (t : ℝ) : ℝ :=
  amplitude n * ∑ j : Fin (2^n), ω (2^n+j.val)*levelTent n j.val t

def partialValue (m : ℕ) (ω : Seed) (t : ℝ) : ℝ :=
  t*ω 0 + ∑ n ∈ Finset.range m, levelValue n ω t

theorem partialPath_apply (m : ℕ) (ω : Seed) (t : Icc (0:ℝ) 1) :
    partialPath m ω t = partialValue m ω t := by
  simp only [partialPath,partialValue,levelValue,ContinuousMap.add_apply,
    ContinuousMap.sum_apply,rootPath_apply,levelPath_apply]

theorem partialValue_zero (ω : Seed) (t : ℝ) : partialValue 0 ω t = t*ω 0 := by
  simp [partialValue]

theorem partialValue_succ (m : ℕ) (ω : Seed) (t : ℝ) :
    partialValue (m+1) ω t = partialValue m ω t + levelValue m ω t := by
  simp only [partialValue,Finset.sum_range_succ]
  ring

theorem levelValue_gridPoint {m n : ℕ} (hmn : m ≤ n) (ω : Seed) (r : ℕ) :
    levelValue n ω (gridPoint m r) = 0 := by
  simp only [levelValue,levelTent_gridPoint hmn,mul_zero,Finset.sum_const_zero]

theorem levelValue_gridMidpoint (n : ℕ) (ω : Seed) {j : ℕ} (hj : j < 2^n) :
    levelValue n ω (gridPoint (n+1) (2*j+1)) = amplitude n*ω (2^n+j) := by
  classical
  unfold levelValue
  congr 1
  simp only [levelTent_gridMidpoint]
  have he : ∀ k : Fin (2^n), (k.val=j) ↔ k=⟨j,hj⟩ := fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [he]
  simp

theorem levelValue_old_midpoint {n m : ℕ} (hnm : n < m) (ω : Seed) (r : ℕ) :
    levelValue n ω (gridPoint (m+1) (2*r+1)) =
      (levelValue n ω (gridPoint m r)+levelValue n ω (gridPoint m (r+1)))/2 := by
  simp only [levelValue,levelTent_old_midpoint hnm]
  simp_rw [← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  ring

theorem gridPoint_midpoint (m r : ℕ) :
    gridPoint (m+1) (2*r+1) = (gridPoint m r+gridPoint m (r+1))/2 := by
  unfold gridPoint
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem partialValue_midpoint (m : ℕ) (ω : Seed) (r : ℕ) :
    partialValue m ω (gridPoint (m+1) (2*r+1)) =
      (partialValue m ω (gridPoint m r)+partialValue m ω (gridPoint m (r+1)))/2 := by
  have hs : (∑ n ∈ Finset.range m, levelValue n ω (gridPoint (m+1) (2*r+1))) =
      ((∑ n ∈ Finset.range m, levelValue n ω (gridPoint m r))+
        ∑ n ∈ Finset.range m, levelValue n ω (gridPoint m (r+1)))/2 := by
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    exact levelValue_old_midpoint (Finset.mem_range.mp hn) ω r
  unfold partialValue
  rw [hs,gridPoint_midpoint]
  ring

def dyadicValue (m : ℕ) (ω : Seed) (r : ℕ) : ℝ := partialValue m ω (gridPoint m r)

theorem dyadicValue_zero (ω : Seed) (r : ℕ) : dyadicValue 0 ω r = (r:ℝ)*ω 0 := by
  simp [dyadicValue,partialValue_zero,gridPoint]

theorem dyadicValue_even (m : ℕ) (ω : Seed) (r : ℕ) :
    dyadicValue (m+1) ω (2*r) = dyadicValue m ω r := by
  simp only [dyadicValue,gridPoint_even,partialValue_succ,levelValue_gridPoint le_rfl,add_zero]

theorem dyadicValue_odd (m : ℕ) (ω : Seed) {r : ℕ} (hr : r < 2^m) :
    dyadicValue (m+1) ω (2*r+1) =
      (dyadicValue m ω r+dyadicValue m ω (r+1))/2 + amplitude m*ω (2^m+r) := by
  rw [dyadicValue,partialValue_succ,partialValue_midpoint,levelValue_gridMidpoint m ω hr]
  rfl

theorem seriesPath_gridTime (m : ℕ) (ω : Seed)
    (hω : Summable (fun n => levelPath n ω)) (r : Fin (2^m+1)) :
    seriesPath ω (gridTime m r) = dyadicValue m ω r.val := by
  rw [seriesPath_apply ω hω]
  have ht : (∑' n, levelPath n ω (gridTime m r)) =
      ∑ n ∈ Finset.range m, levelPath n ω (gridTime m r) := by
    apply tsum_eq_sum
    intro n hn
    exact levelPath_gridTime (by simpa only [Finset.mem_range,not_lt] using hn) ω r
  rw [ht]
  simp only [dyadicValue,partialValue,levelValue,gridTime,levelPath_apply]

theorem ae_seriesPath_gridTime (m : ℕ) (r : Fin (2^m+1)) :
    ∀ᵐ ω ∂seedMeasure, seriesPath ω (gridTime m r) = dyadicValue m ω r.val := by
  filter_upwards [ae_summable_levelPath] with ω hω
  exact seriesPath_gridTime m ω hω r

end SqrtDiffusion.Diffusion.Brownian
