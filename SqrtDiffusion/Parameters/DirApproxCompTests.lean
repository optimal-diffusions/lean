import SqrtDiffusion.Parameters.DirApproxCompMargins

/-! # Completeness (iii): margins of the tests under `eq:schedule`

* `mixed_source_le`: `e B_src ≤ 1/(2𝔏₂)` (the sharper form of `j0_le`, whose proof shows it);
* `mixed_margin`: `j_c + e B_src + η_mix ≤ κ_mix ℓ_mix` for `j_c = 2 θ c/𝔏₂` (`2 θ c ≤ 1/8`) and `κ_mix ≥ 1`.
  The upper bound `κ_mix ≤ 2` of `DirApproxConsts` is untouched; completeness of the mixed-time test needs the
  critical value `κ_mix ℓ_mix` to exceed `η_mix + e B_src + j_c`, i.e. `κ_mix ≥ 1` suffices.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `e · B_src ≤ 1/(2𝔏₂)` for the mixed-time source budget of `eq:schedule`
(`p = 𝔏₁`, `c₀ = 1/32`, `C₀ = rate = 1`, `D = 12𝔡₂`, `L_cov = 12 L_h`). -/
theorem mixed_source_le {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) :
    Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) ≤
      1 / (2 * S.L2) := by
  have hL2 := S.L2_pos
  have hmar := S.sched.retainedCal_mixed_time_margin S.A S.retained hh hhi
  have hab := S.absorb (K := 342144) (X := S.L1 * (h * S.tol h) + h ^ 2 * S.d2)
    (le_dirApproxKlMin (by
      have := (dirApproxM_ge S.X).1
      nlinarith)) (by
      have := S.sched.tolerance_pos h
      have := S.d2_pos
      have := S.L1_pos
      positivity)
  have hθ : S.A.θ ≤ 1 / 4 := S.bounds.θ_le.trans (by
    unfold dirApproxThetaMax
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hexp := S.exp_neg_L1_le
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hB : Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) ≤
      114048 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 5 * Real.exp (-S.L1) := by
    unfold Tests.mixedTimeSourceBudget
    have e1 : Real.exp (-1 * S.L1) = Real.exp (-S.L1) := by ring_nf
    rw [e1]
    have := S.sched.tolerance_pos h
    have := S.d2_pos
    have := S.L1_pos
    have h1 : 0 ≤ S.L1 * (h * S.tol h) := by positivity
    norm_num
    nlinarith
  have hB0 : 0 ≤ Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) := by
    unfold Tests.mixedTimeSourceBudget
    have := S.sched.tolerance_pos h
    have := S.d2_pos
    have := S.L1_pos
    positivity
  have h3 : Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) ≤
      342144 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 15 * Real.exp (-S.L1) := by
    calc _ ≤ 3 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) :=
          mul_le_mul_of_nonneg_right he hB0
      _ ≤ 3 * (114048 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 5 * Real.exp (-S.L1)) := by linarith
      _ = _ := by ring
  have h4 : 15 * Real.exp (-S.L1) ≤ 1 / (4 * S.L2) := by
    have h5 : 15 * (1 / (60 * S.L2 ^ 2)) = 1 / (4 * S.L2 ^ 2) := by field_simp; ring
    have h6 : 1 / (4 * S.L2 ^ 2) ≤ 1 / (4 * S.L2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [S.one_lt_L2])
    have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 15)
    linarith
  have h7 : 342144 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) ≤ 1 / (4 * S.L2) := by
    have h8 : S.A.θ / S.L2 ≤ 1 / (4 * S.L2) := by
      rw [div_le_div_iff₀ hL2 (by positivity)]
      nlinarith
    exact hab.trans (hmar.trans h8)
  have h9 : 1 / (2 * S.L2) = 1 / (4 * S.L2) + 1 / (4 * S.L2) := by field_simp; ring
  linarith

/-- **The mixed-time margin of completeness**: `j_c + e B_src + η_mix ≤ κ_mix ℓ_mix` with `j_c = 2 θ c/𝔏₂`,
`η_mix = 1/(4𝔏₂)`, `ℓ_mix = 1/𝔏₂`, for `κ_mix ≥ 1` and `2 θ c ≤ 1/8`. -/
theorem mixed_margin (hκ1 : 1 ≤ S.X.κmix) {h θc : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC)
    (hθc : 2 * θc ≤ 1 / 8) :
    2 * θc / S.L2 +
        Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) +
      1 / (4 * S.L2) ≤ S.X.κmix * (1 / S.L2) := by
  have hL2 := S.L2_pos
  have h1 := S.mixed_source_le hh hhi
  have h2 : 2 * θc / S.L2 ≤ (1 / 8) / S.L2 := div_le_div_of_nonneg_right hθc hL2.le
  have h3 : (1 : ℝ) * (1 / S.L2) ≤ S.X.κmix * (1 / S.L2) :=
    mul_le_mul_of_nonneg_right hκ1 (by positivity)
  have e : (1 / 8 : ℝ) / S.L2 + 1 / (2 * S.L2) + 1 / (4 * S.L2) = (7 / 8) * (1 / S.L2) := by
    field_simp; ring
  have h4 : (7 / 8 : ℝ) * (1 / S.L2) ≤ 1 * (1 / S.L2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith


/-- `L_h ≥ 𝔏₂³` on coarse intervals (`h L_h = 𝔏₂⁻⁴`, `h ≤ h_c ≤ 𝔏₂⁻⁷`). -/
theorem tol_ge_L2_cube {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    S.L2 ^ 3 ≤ S.tol h := by
  have hL2 := S.L2_pos
  have he := S.sched.step_mul_tolerance_eq hh hlo
  have hC := S.sched.retainedCal_hC_le_inv_L2_pow
  have h1 : h ≤ 1 / S.L2 ^ 7 := hhi.trans hC
  have h2 : S.L2 ^ 3 * h ≤ S.L2 ^ 3 * (1 / S.L2 ^ 7) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : S.L2 ^ 3 * (1 / S.L2 ^ 7) = 1 / S.L2 ^ 4 := by field_simp
  have h4 : S.L2 ^ 3 * h ≤ h * S.tol h := by
    have : h * S.tol h = 1 / S.L2 ^ 4 := he
    linarith
  have h5 : h * S.L2 ^ 3 ≤ h * S.tol h := by linarith
  exact le_of_mul_le_mul_left h5 hh

set_option maxHeartbeats 800000 in
/-- **The Euler margin of completeness**: the tested quantity at the computed Euler point,
`3 L_g + (B_virt + 18 L_g h E + E)²` (`dirComp_euler_target_le`), is at most `κ L_h/20`, for the exact-score
covariance `≤ c_V L_h` (`L_g ≤ 1 + c_V L_h`), the exact mean displacement `B_virt ≤ c_V √L_h`
(`c_V ≤ κ/200`, `κ = κ_mom`) and the cache error `E ≤ E_c`. -/
theorem euler_margin {h cV Lg Bvirt E : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hcV0 : 0 ≤ cV) (hcV : cV ≤ S.X.κ / 200) (hLg0 : 0 ≤ Lg) (hLg : Lg ≤ 1 + cV * S.tol h)
    (hB0 : 0 ≤ Bvirt) (hB : Bvirt ≤ cV * Real.sqrt (S.tol h)) (hE0 : 0 ≤ E) (hE : E ≤ S.Ec h) :
    3 * Lg + (Bvirt + 18 * Lg * h * E + E) ^ 2 ≤ S.X.κ * S.tol h / 20 := by
  have hκ := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have hL2 := S.L2_pos
  have hL2one := S.L2_ge_one
  have hLtol := S.tol_ge_L2_cube hh hlo hhi
  have htol := S.tol_pos h
  set L := S.tol h with hLdef
  have hM := (dirApproxM_ge S.X).1
  have hκM : 1 / S.X.κ ≤ dirApproxM S.X := (dirApproxM_ge S.X).2.2.2.1
  have hbig : ∀ C : ℝ, 0 ≤ C → C ≤ 1000 * 10 ^ 6 → C / S.X.κ ≤ S.L2 ^ 3 := by
    intro C hC0 hC
    have h1 : C / S.X.κ ≤ dirApproxKlMin S.X := by
      apply le_dirApproxKlMin
      have : C / S.X.κ = C * (1 / S.X.κ) := by ring
      rw [this]
      calc C * (1 / S.X.κ) ≤ (1000 * 10 ^ 6) * dirApproxM S.X :=
            mul_le_mul hC hκM (by positivity) (by norm_num)
        _ ≤ 10 ^ 9 * dirApproxM S.X := by nlinarith
    have h2 := S.K_le_L1 h1
    have h3 : S.L1 ≤ S.L2 ^ 3 := by
      have := S.L1_le_L2
      have h4 : S.L2 ≤ S.L2 ^ 3 := by nlinarith [pow_le_pow_right₀ hL2one (show 1 ≤ 3 by norm_num)]
      linarith
    linarith
  have hb1 : 300 / S.X.κ ≤ S.L2 ^ 3 := hbig 300 (by norm_num) (by norm_num)
  have hb2 : 2738000 / S.X.κ ≤ S.L2 ^ 3 := hbig 2738000 (by norm_num) (by norm_num)
  -- 3 ≤ κ L/100,  2738 / L2^3 ≤ κ/1000
  have hc3 : 3 ≤ S.X.κ * L / 100 := by
    have : 300 / S.X.κ ≤ L := hb1.trans hLtol
    rw [div_le_iff₀ hκ] at this
    linarith [mul_comm S.X.κ L]
  -- E² ≤ L / L2³
  have hEsq : E ^ 2 ≤ L / S.L2 ^ 3 := by
    have h1 := S.Ec_le_E hhi
    have h2 := S.E_le (h := h)
    have h3 : E ≤ Real.sqrt (L / S.L2) / S.L2 := hE.trans (h1.trans h2)
    have h4 : (Real.sqrt (L / S.L2) / S.L2) ^ 2 = L / S.L2 ^ 3 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    calc E ^ 2 ≤ (Real.sqrt (L / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ hE0 h3 2
      _ = _ := h4
  have hEL : 2738 * E ^ 2 ≤ S.X.κ * L / 1000 := by
    have h1 : 2738 * (L / S.L2 ^ 3) ≤ S.X.κ * L / 1000 := by
      have : 2738000 / S.X.κ ≤ S.L2 ^ 3 := hb2
      rw [div_le_iff₀ hκ] at this
      have h5 : 2738 * (L / S.L2 ^ 3) = 2738 * L / S.L2 ^ 3 := by ring
      rw [h5, div_le_iff₀ (by positivity)]
      have h6 := mul_le_mul_of_nonneg_right this htol.le
      linarith
    have h2 : 2738 * E ^ 2 ≤ 2738 * (L / S.L2 ^ 3) := mul_le_mul_of_nonneg_left hEsq (by norm_num)
    linarith
  -- Lg h ≤ 2
  have hh1 : h ≤ 1 := hhi.trans S.hC_le_one
  have hhL : h * L = 1 / S.L2 ^ 4 := S.sched.step_mul_tolerance_eq hh hlo
  have hhL1 : h * L ≤ 1 := by
    rw [hhL]
    have : (1 : ℝ) ≤ S.L2 ^ 4 := one_le_pow₀ hL2one
    rw [div_le_one (by positivity)]; exact this
  have hcV1 : cV ≤ 1 := by linarith
  have hLgh : Lg * h ≤ 2 := by
    have h1 : Lg * h ≤ (1 + cV * L) * h := mul_le_mul_of_nonneg_right hLg hh.le
    have h2 : (1 + cV * L) * h = h + cV * (h * L) := by ring
    have h3 : cV * (h * L) ≤ 1 := by
      have := mul_le_mul hcV1 hhL1 (by positivity) (by norm_num)
      linarith
    linarith
  have hsmall : 18 * Lg * h * E + E ≤ 37 * E := by
    have h1 : 18 * (Lg * h) * E ≤ 36 * E := by
      have := mul_le_mul_of_nonneg_right hLgh hE0
      linarith
    have e : 18 * Lg * h * E = 18 * (Lg * h) * E := by ring
    linarith
  have hsq : (Bvirt + 18 * Lg * h * E + E) ^ 2 ≤ 2 * Bvirt ^ 2 + 2738 * E ^ 2 := by
    have h1 : Bvirt + 18 * Lg * h * E + E ≤ Bvirt + 37 * E := by linarith
    have h2 : 0 ≤ Bvirt + 18 * Lg * h * E + E := by
      have : 0 ≤ 18 * Lg * h * E := by positivity
      linarith
    have h3 : (Bvirt + 18 * Lg * h * E + E) ^ 2 ≤ (Bvirt + 37 * E) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : (Bvirt + 37 * E) ^ 2 ≤ 2 * Bvirt ^ 2 + 2 * (37 * E) ^ 2 := by
      nlinarith [sq_nonneg (Bvirt - 37 * E)]
    have h5 : 2 * (37 * E) ^ 2 = 2738 * E ^ 2 := by ring
    linarith
  have hB2 : Bvirt ^ 2 ≤ cV ^ 2 * L := by
    have := pow_le_pow_left₀ hB0 hB 2
    rw [mul_pow, Real.sq_sqrt htol.le] at this
    exact this
  have hcV2 : cV ^ 2 ≤ cV := by nlinarith
  have hcVk : cV ≤ S.X.κ / 200 := hcV
  have hcL : cV * L ≤ S.X.κ / 200 * L := mul_le_mul_of_nonneg_right hcVk htol.le
  have hterm2 : 2 * Bvirt ^ 2 ≤ S.X.κ * L / 100 := by
    have h1 : 2 * Bvirt ^ 2 ≤ 2 * (cV ^ 2 * L) := by linarith
    have h2 : cV ^ 2 * L ≤ cV * L := mul_le_mul_of_nonneg_right hcV2 htol.le
    linarith
  have hLg3 : 3 * Lg ≤ 3 + 3 * (cV * L) := by linarith
  linarith

end DirApproxSchedData
end SqrtDiffusion.Parameters
