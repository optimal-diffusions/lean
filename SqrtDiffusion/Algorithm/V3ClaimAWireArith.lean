import SqrtDiffusion.Algorithm.V3CorrectorTwoRadii

/-!
# Claim A: the arithmetic of the clipping term and of the cost constant

`aloc_arith`: for the clipping radius `R` with `R² h/η ≤ 1`, the moment order `p ≥ 3𝔏₁` and the simulation error `εs`,
the exponentially small terms of `claimA_two_radii` satisfy
`3 [δ₁ + (1/4η)(2R)² clock(h) √δ₁ + 2 εs] ≤ 9 e^{-𝔏₁} + 6 εs`, with `δ₁ = (1/4η) clock(h) √(exp((R/√(2η))² clock h)) R² 2^{-p}`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3

theorem aloc_arith {η h R p L1 εs δ₁ : ℝ} (hη : 0 < η) (hh : 0 < h) (hsmall : 2 * η * h ≤ Real.log 2)
    (hρ : R ^ 2 * h / η ≤ 1) (hp : 3 * L1 ≤ p) (hL1 : 0 ≤ L1)
    (hδ : δ₁ = 1 / (4 * η) * (correctorClock η h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 *
            correctorClock η h)) * (R ^ 2 * ((2 : ℝ) ^ p)⁻¹)))) :
    3 * (δ₁ + 1 / (4 * η) * ((2 * R) ^ 2 * correctorClock η h * Real.sqrt δ₁) + 2 * εs) ≤
      9 * Real.exp (-L1) + 6 * εs := by
  set T := correctorClock η h with hT
  have hT0 : 0 ≤ T := correctorClock_nonneg hη hh.le
  have hT2 : T ≤ 2 * h := correctorClock_le_two_mul hη hh.le hsmall
  -- R² T / η ≤ 2
  have hρ' : R ^ 2 * T / η ≤ 2 := by
    have : R ^ 2 * T / η ≤ R ^ 2 * (2 * h) / η := by gcongr
    calc R ^ 2 * T / η ≤ R ^ 2 * (2 * h) / η := this
      _ = 2 * (R ^ 2 * h / η) := by ring
      _ ≤ 2 := by linarith
  have hs2 : (Real.sqrt (2 * η)) ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
  have hexpo : (R / Real.sqrt (2 * η)) ^ 2 * T = R ^ 2 * T / η / 2 := by
    rw [div_pow, hs2]; field_simp
  have hexp1 : Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.2; rw [hexpo]; linarith
  have hsq : Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) ≤ 2 := by
    calc Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) ≤ Real.sqrt (Real.exp 1) :=
          Real.sqrt_le_sqrt hexp1
      _ ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have := Real.exp_one_lt_d9
        nlinarith
  have hsq0 : 0 ≤ Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) := Real.sqrt_nonneg _
  -- 2^{-p} ≤ exp(-2 L1)
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h2p : ((2 : ℝ) ^ p)⁻¹ ≤ Real.exp (-(2 * L1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have : 2 * L1 ≤ Real.log 2 * p := by nlinarith
    linarith
  have h2p0 : 0 ≤ ((2 : ℝ) ^ p)⁻¹ := by positivity
  -- δ₁ ≤ exp(-2 L1)
  have hδ0 : 0 ≤ δ₁ := by rw [hδ]; positivity
  have hδ1 : δ₁ ≤ Real.exp (-(2 * L1)) := by
    rw [hδ]
    have e : 1 / (4 * η) * (T * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) *
        (R ^ 2 * ((2 : ℝ) ^ p)⁻¹))) =
        (R ^ 2 * T / η) / 4 * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) * ((2 : ℝ) ^ p)⁻¹) := by
      field_simp
    rw [e]
    have a1 : Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) * ((2 : ℝ) ^ p)⁻¹ ≤
        2 * Real.exp (-(2 * L1)) := mul_le_mul hsq h2p h2p0 (by norm_num)
    have a2 : 0 ≤ R ^ 2 * T / η := by positivity
    calc (R ^ 2 * T / η) / 4 * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 * T)) * ((2 : ℝ) ^ p)⁻¹)
        ≤ (2 : ℝ) / 4 * (2 * Real.exp (-(2 * L1))) := by
          apply mul_le_mul (by linarith) a1 (by positivity) (by norm_num)
      _ = Real.exp (-(2 * L1)) := by ring
  -- √δ₁ ≤ exp(-L1)
  have hsδ : Real.sqrt δ₁ ≤ Real.exp (-L1) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc δ₁ ≤ Real.exp (-(2 * L1)) := hδ1
      _ = Real.exp (-L1) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  -- X ≤ 2 exp(-L1)
  have hX : 1 / (4 * η) * ((2 * R) ^ 2 * T * Real.sqrt δ₁) ≤ 2 * Real.exp (-L1) := by
    have e : 1 / (4 * η) * ((2 * R) ^ 2 * T * Real.sqrt δ₁) = (R ^ 2 * T / η) * Real.sqrt δ₁ := by
      field_simp; ring
    rw [e]
    have a2 : 0 ≤ R ^ 2 * T / η := by positivity
    exact (mul_le_mul hρ' hsδ (Real.sqrt_nonneg _) (by norm_num)).trans (le_of_eq rfl)
  have hE1 : Real.exp (-(2 * L1)) ≤ Real.exp (-L1) := Real.exp_le_exp.2 (by linarith)
  have hE0 : Real.exp (-L1) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  nlinarith [Real.exp_pos (-L1)]

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
