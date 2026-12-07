import SqrtDiffusion.Diffusion.BrownianTent
import SqrtDiffusion.Diffusion.BrownianSeed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Actual continuous level paths and their sup-norm bounds -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory Set
open scoped BigOperators

abbrev UnitPath := ForcingPath 0 1 ℝ

def tentPath (n j : ℕ) : UnitPath :=
  ⟨fun t => levelTent n j t, (continuous_levelTent n j).comp continuous_subtype_val⟩

def amplitude (n : ℕ) : ℝ := (1/2)*(1/Real.sqrt 2)^n

theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

theorem amplitude_sq (n : ℕ) : amplitude n ^ 2 = (1/4)*(1/2)^n := by
  have h : (1/Real.sqrt 2)^2 = (1/2:ℝ) := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [amplitude,mul_pow,pow_right_comm,h]
  norm_num

def levelPath (n : ℕ) (ω : Seed) : UnitPath :=
  amplitude n • ∑ j : Fin (2^n), ω (2^n+j.val) • tentPath n j.val

theorem levelPath_apply (n : ℕ) (ω : Seed) (t : Icc (0:ℝ) 1) :
    levelPath n ω t = amplitude n * ∑ j : Fin (2^n), ω (2^n+j.val)*levelTent n j.val t := by
  simp [levelPath,tentPath]

theorem measurable_levelPath (n : ℕ) : Measurable (levelPath n) := by
  unfold levelPath
  fun_prop

theorem levelPath_left (n : ℕ) (ω : Seed) : levelPath n ω ⟨0,by norm_num⟩ = 0 := by
  simp [levelPath_apply,levelTent_zero]

theorem levelPath_right (n : ℕ) (ω : Seed) : levelPath n ω ⟨1,by norm_num⟩ = 0 := by
  simp [levelPath_apply,levelTent_one]

theorem level_sum_abs_le (n : ℕ) (ω : Seed) {R : ℝ} (hR : 0 ≤ R)
    (hω : ∀ j : Fin (2^n), |ω (2^n+j.val)| ≤ R) (t : ℝ) :
    |∑ j : Fin (2^n), ω (2^n+j.val)*levelTent n j.val t| ≤ R := by
  classical
  by_cases hex : ∃ j : Fin (2^n), levelTent n j.val t ≠ 0
  · obtain ⟨j,hj⟩ := hex
    have hs : (∑ k : Fin (2^n), ω (2^n+k.val)*levelTent n k.val t) =
        ω (2^n+j.val)*levelTent n j.val t := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        have hk : levelTent n k.val t = 0 := by
          by_contra hk
          exact hkj (Fin.ext (levelTent_nonzero_unique hk hj))
        rw [hk,mul_zero]
      · simp
    rw [hs,abs_mul,abs_of_nonneg (levelTent_nonneg n j.val t)]
    simpa only [mul_one] using mul_le_mul (hω j) (levelTent_le_one n j.val t)
      (levelTent_nonneg n j.val t) hR
  · have hz : ∀ j : Fin (2^n), levelTent n j.val t = 0 := by simpa using hex
    simpa only [hz,mul_zero,Finset.sum_const_zero,abs_zero] using hR

theorem levelPath_norm_le (n : ℕ) (ω : Seed) {R : ℝ} (hR : 0 ≤ R)
    (hω : ∀ j : Fin (2^n), |ω (2^n+j.val)| ≤ R) :
    ‖levelPath n ω‖ ≤ amplitude n * R := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (amplitude_pos n).le hR)).mpr
  intro t
  rw [Real.norm_eq_abs,levelPath_apply,abs_mul,abs_of_pos (amplitude_pos n)]
  exact mul_le_mul_of_nonneg_left (level_sum_abs_le n ω hR hω t) (amplitude_pos n).le

def unitTimePath : UnitPath := ⟨fun t => (t:ℝ), continuous_subtype_val⟩

def rootPath (ω : Seed) : UnitPath := ω 0 • unitTimePath

theorem rootPath_apply (ω : Seed) (t : Icc (0:ℝ) 1) : rootPath ω t = (t:ℝ)*ω 0 := by
  simp [rootPath,unitTimePath,mul_comm]

theorem measurable_rootPath : Measurable rootPath := by
  unfold rootPath
  fun_prop

end SqrtDiffusion.Diffusion.Brownian
