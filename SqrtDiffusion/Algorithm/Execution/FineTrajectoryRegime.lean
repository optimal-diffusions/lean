import SqrtDiffusion.Algorithm.Execution.FineTrajectoryTrace

/-! # The numerical regime of the fine induction is non-vacuous and is a cube condition (T4 / F3)

`J³ h d₁ ≪ 1` of the manuscript, with an explicit absolute threshold: if
`J³ h d₁ ≤ fineSmallness c C N` (`J = N + 1 ≥ 2`) then `FineDensityRegime c C d₁ h N` holds, i.e. every
numerical hypothesis of `FineTrajectoryInduction`, `FineTrajectoryReal`, `FineTrajectoryTrace`,
`FineTrajectoryDensity` is satisfied.  The threshold depends only on `c, C` and (through the Lebesgue
constant `Λ = 6 + 2 log N`) on `N`. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior

/-- The explicit threshold for `J³ h d₁`, `J = N + 1`: the minimum of the seven conditions. -/
def fineSmallness (c C : ℝ) (N : ℕ) : ℝ :=
  min (4 * fineLocalRadius c C)
    (min (1 / (864 * fineLocalMeanSpaceConstant c C))
      (min 1
        (min (fineLocalRadius c C / (216 * fineLocalMeanTimeConstant c C))
          (min (Real.sqrt (3 * C / c) / (432 * fineLocalMeanTimeConstant c C))
            (4 / (5 * lebesgueLog N * fineLocalCovConstant c C))))))

/-- **The regime is a cube condition**: `J³ h d₁ ≤ fineSmallness c C N` implies `FineDensityRegime`. -/
theorem fineDensityRegime_of_cube_le {c C d1 h : ℝ} {N : ℕ} (hc : 0 < c) (hC : 1 ≤ C)
    (hd1 : 1 ≤ d1) (hh : 0 < h) (hN : 0 < N)
    (hx : ((N + 1 : ℕ) : ℝ) ^ 3 * (h * d1) ≤ fineSmallness c C N) :
    FineDensityRegime c C d1 h N := by
  set x := ((N + 1 : ℕ) : ℝ) ^ 3 * (h * d1) with hxdef
  have hJ2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ N + 1 := by omega
    exact_mod_cast this
  have hJ3 : (8 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hJ2 3
  have hpos : 0 ≤ h * d1 := by positivity
  have hhd : h * d1 ≤ x / 8 := by
    rw [hxdef]
    nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hA := fineLocalMeanTimeConstant_pos hc hC
  have hB0 := fineLocalMeanSpaceConstant_nonneg hc hC
  have hB : 0 < fineLocalMeanSpaceConstant c C := by
    unfold fineLocalMeanSpaceConstant
    have : 0 < C := by linarith
    positivity
  have hD : 0 < fineLocalCovConstant c C := by
    unfold fineLocalCovConstant
    have : 0 < C := by linarith
    positivity
  have hΛ : 1 ≤ lebesgueLog N := one_le_lebesgueLog N
  have hc1 := fineLocalRadius_pos hc hC
  set A := fineLocalMeanTimeConstant c C with hAdef
  set B := fineLocalMeanSpaceConstant c C with hBdef
  set D := fineLocalCovConstant c C with hDdef
  set c₁ := fineLocalRadius c C with hc₁
  set Λ := lebesgueLog N with hΛdef
  have hmin := hx
  unfold fineSmallness at hmin
  have m1 : x ≤ 4 * c₁ := hmin.trans (min_le_left _ _)
  have m2 : x ≤ 1 / (864 * B) :=
    hmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : x ≤ 1 :=
    hmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have m4 : x ≤ c₁ / (216 * A) :=
    hmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have m5 : x ≤ Real.sqrt (3 * C / c) / (432 * A) :=
    hmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have m6 : x ≤ 4 / (5 * Λ * D) :=
    hmin.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hKdef : fineDisplacementConstant c C (N + 1) = 432 * A * ((N + 1 : ℕ) : ℝ) ^ 3 := by
    unfold fineDisplacementConstant; rw [hAdef]
  have hKhd : fineDisplacementConstant c C (N + 1) * (h * d1) = 432 * A * x := by
    rw [hKdef, hxdef]; ring
  have hm2' : 864 * B * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at m2
    linarith
  refine ⟨⟨hc, hC, hd1, hh, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- margin
    linarith
  · -- mean
    have : 2 * B * fineDisplacementConstant c C (N + 1) * (h * d1) = 864 * A * B * x := by
      rw [mul_assoc (2 * B), hKhd]; ring
    rw [this]
    nlinarith
  · -- radius
    have h1 : 4 * fineDisplacementConstant c C (N + 1) * (h * d1) ^ 2 =
        4 * (432 * A * x) * (h * d1) := by rw [← hKhd]; ring
    rw [h1]
    have h2 : 4 * (432 * A * x) * (h * d1) ≤ 4 * (432 * A * x) * (x / 8) := by gcongr
    have h3 : 4 * (432 * A * x) * (x / 8) = 216 * A * x * x := by ring
    have h4 : 216 * A * x * x ≤ 216 * A * x := by
      have := mul_le_mul_of_nonneg_left m3 (by positivity : 0 ≤ 216 * A * x)
      linarith
    have h5 : x * (216 * A) ≤ c₁ := by rwa [le_div_iff₀ (by positivity)] at m4
    nlinarith
  · -- kappa
    rw [hKhd]
    have h1 : 432 * A * x ≤ Real.sqrt (3 * C / c) := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at m5
    have h2 : (432 * A * x) ^ 2 ≤ 3 * C / c := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [le_div_iff₀ hc] at h2
    nlinarith
  · -- jac
    have h5 : x * (5 * Λ * D) ≤ 4 := by
      rwa [le_div_iff₀ (by positivity)] at m6
    have : 10 * Λ * h * (D * d1) = 10 * Λ * D * (h * d1) := by ring
    rw [this]
    have hP : 0 ≤ 10 * Λ * D := by positivity
    calc 10 * Λ * D * (h * d1) ≤ 10 * Λ * D * (x / 8) := by gcongr
      _ = x * (5 * Λ * D) / 4 := by ring
      _ ≤ 1 := by linarith

end SqrtDiffusion.Algorithm.Execution
