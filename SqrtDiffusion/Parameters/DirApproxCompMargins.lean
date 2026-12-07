import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompExact

/-! # Completeness (iii), numerical margins of the direct coarse step

Gap map items (1) and (2) of `docs/implementation/T5-completeness.md`.

For `S : DirApproxSchedData`, a coarse step size `h` (`h_f ≤ h ≤ h_c`) and the unweakened exact-score
residual `r = prefactor · J³ √d₁ / (26/25)^J` of `Algorithm/DirectApprox/DirApproxCompExact`:

* `panel_residual_margin`: `r ≤ ε_h/(2 C_est log J_val)`;
* `rest_margin`: the remaining terms of `hsum` of `dirRes_coarse_accepts_of_exact`
  (`e^h ε_e + Λ_I((1+e^h) ε_e + L D*) + L D*`, `ε_e = K_est E_h`, `L ≤ 8000 L_h`) are at most `ε_h/(2 C_est log J_val)`;
* `hsum`: their sum is at most `ε_h/(C_est log J_val)` (the form of `hsum`);
* `Vb_le_Omega`: the nodal bound `V_b` of `dirRes_coarse_sound` is at most `Ω_h`, hence `hgrid` holds at `J_val`
  (`grid_of_le_Omega`).

New hypotheses, none of which edits an existing structure (all are monotone lower bounds, chosen in the order
of the manuscript: the analysis constants first, `C_{𝔏₁}` last):
`DirApproxCompBounds A` (`C_L ≥ 1`, `K_est ≥ 1`, `C_res ≥ 2 C_est`, `C_poly` large against the absolute
`directCoarseResidualPrefactor`)
and `DirApproxCompExtra c` (`32 √C(2) ≤ C_{𝔏₁}`, an absolute constant).
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Predictor Algorithm.Execution

/-- Extra lower bounds on the analysis constants of the completeness margins: the constant `C_res` of
`(𝔡₂𝔏₂)^C(ρ_*^{1-J} + ...) ≤ ε_h/(C log J_val)` dominates `2 C_est`, and the exponent `C_poly` absorbs the
absolute prefactor of the exact residual (`2^{C_poly - 1} ≥` prefactor). -/
structure DirApproxCompBounds (A : RetainedAnalysis) : Prop where
  CL_ge : 1 ≤ A.CL
  Kest_ge : 1 ≤ A.Kest
  Cres_ge : 2 * A.Cest ≤ A.Cres
  Cpoly_ge : directCoarseResidualPrefactor ≤ 2 ^ (A.Cpoly - 1)

/-- A monotone lower bound on `C_{𝔏₁}` by an absolute constant (for `V_b ≤ Ω_h`). -/
def DirApproxCompExtra (c : Constants) : Prop :=
  32 * Real.sqrt (interpolationRemainderConstant 2) ≤ c.CL1

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `(C₀ + 1)² ≤ 𝔏₁/64` from the aggregate loss coefficient `16 (K_l² + 1)(C₀ + 1)² ≤ (θ/2) C_{𝔏₁}`. -/
theorem C0_sq_le : (S.c.C0 + 1) ^ 2 ≤ S.L1 / 64 := by
  have hK : 16 * (S.c.C0 + 1) ^ 2 ≤ retainedKmaster S.c S.A := by
    unfold retainedKmaster
    have h1 := S.A.one_le_Kl
    have h2 : 0 ≤ 4 * S.c.Cclip ^ 2 := by positivity
    have h3 : 0 ≤ 2 * S.A.Kest * S.A.Cest * S.c.C0 := by
      have := S.A.Kest_nonneg; have := S.A.Cest_pos; have := S.c.one_le_C0; positivity
    have h4 : 1 ≤ S.A.Kl ^ 2 + 1 := by nlinarith
    have h5 : 0 ≤ (S.c.C0 + 1) ^ 2 := sq_nonneg _
    nlinarith
  have := S.sched.common.retainedCal_K_le_θ S.A S.retained hK
  have hθ := S.A.θ_le_quarter
  have hL := S.L1_pos
  show _ ≤ S.sched.common.L1 / 64
  nlinarith

theorem C0_le_L1 : S.c.C0 ≤ S.L1 / 64 := by
  have h := S.C0_sq_le
  have h0 := S.c.one_le_C0
  nlinarith

/-- `K_est C_est C₀ ≤ 𝔏₁/8`. -/
theorem Kest_Cest_C0_le : S.A.Kest * S.A.Cest * S.c.C0 ≤ S.L1 / 8 := by
  have hK : 2 * S.A.Kest * S.A.Cest * S.c.C0 ≤ retainedKmaster S.c S.A := by
    unfold retainedKmaster
    have h1 := S.A.one_le_Kl
    have h2 : 0 ≤ 4 * S.c.Cclip ^ 2 := by positivity
    have h4 : 0 ≤ 16 * (S.A.Kl ^ 2 + 1) * (S.c.C0 + 1) ^ 2 := by positivity
    linarith
  have := S.sched.common.retainedCal_K_le_θ S.A S.retained hK
  have hθ := S.A.θ_le_quarter
  have hL := S.L1_pos
  show _ ≤ S.sched.common.L1 / 8
  nlinarith

theorem J_le : (S.J : ℝ) ≤ 2 * (S.c.C0 * S.L1) := S.sched.common.retainedCal_J_le

theorem one_le_J_real : (1 : ℝ) ≤ S.J := S.sched.common.retainedCal_one_le_J

/-- `J³ ≤ 𝔏₂`. -/
theorem J_cube_le_L2 : (S.J : ℝ) ^ 3 ≤ S.L2 := by
  have hJ := S.J_le
  have hJ1 := S.one_le_J_real
  have hC0 := S.c.one_le_C0
  have hL := S.L1_pos
  have hL1 := S.L1_ge
  have hC := S.C0_sq_le
  have h8 := S.L1_pow_eight_le_L2
  have hC1 : S.c.C0 ≤ S.L1 / 64 := S.C0_le_L1
  -- J ≤ 2 C0 L1 ≤ L1^2 / 32
  have hJ2 : (S.J : ℝ) ≤ S.L1 ^ 2 / 32 := by nlinarith
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (S.L1 ^ 2 / 32) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hJ2 3
  have hL8 : (S.L1 ^ 2 / 32) ^ 3 ≤ S.L1 ^ 8 := by
    have h1 : (1 : ℝ) ≤ S.L1 := by linarith
    have : (S.L1 ^ 2 / 32) ^ 3 = S.L1 ^ 6 / 32768 := by ring
    rw [this]
    have h6 : S.L1 ^ 6 ≤ S.L1 ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
    have : (0 : ℝ) ≤ S.L1 ^ 6 := by positivity
    linarith
  linarith


theorem one_le_log_Jval : 1 ≤ Real.log (S.Jval : ℝ) :=
  S.sched.common.retainedCal_one_le_log_Jval S.A S.retained

theorem log_Jval_le : Real.log (S.Jval : ℝ) ≤ 2 * (S.c.C0 * S.L1 ^ 2) :=
  S.sched.common.retainedCal_log_Jval_le

theorem sqrt_d1_le_d2 : Real.sqrt S.d1 ≤ S.d2 := by
  have h1 := S.sched.common.one_lt_d1
  have hd : S.d1 ≤ S.d2 := by
    have := S.L2_ge_one
    show S.sched.common.d1 ≤ S.sched.common.L2 * S.sched.common.d1
    nlinarith
  have hs : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt S.d1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith

/-- **The exact-score residual `r` against `ε_h/(2 C_est log J_val)`** (the unweakened residual of
`exactCoarseTrajectory_hexact`, with the actual startup `h/2^J` irrelevant here: the bound is the geometric term
`ρ_*^{-J}`). -/
theorem panel_residual_margin (hB : DirApproxCompBounds S.A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) :
    directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J ≤
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  have hwide := S.sched.retainedCal_wide_residual_margin S.A S.retained hh hhi
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have hρ1 : (1 : ℝ) ≤ 26 / 25 := by norm_num
  have hJ1 := S.one_le_J_real
  have hJp : 1 ≤ S.J := by exact_mod_cast hJ1
  have hd1 := S.d1_pos
  have hd2 := S.sched.common.one_lt_d2
  have hL2 := S.sixteen_le_L2
  have hCp := S.A.two_le_Cpoly
  -- the polynomial factor
  have hP : directCoarseResidualPrefactor ≤ S.L2 ^ (S.A.Cpoly - 1) := by
    refine hB.Cpoly_ge.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hpoly : directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 ≤
      (S.d2 * S.L2) ^ S.A.Cpoly := by
    have hP0 : 0 ≤ directCoarseResidualPrefactor := by
      linarith [directCoarseResidualPrefactor_one_le]
    have h1 : directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 ≤
        S.L2 ^ (S.A.Cpoly - 1) * S.L2 * S.d2 := by
      apply mul_le_mul (mul_le_mul hP S.J_cube_le_L2 (by positivity) (by positivity))
        S.sqrt_d1_le_d2 (Real.sqrt_nonneg _) (by positivity)
    have h2 : S.L2 ^ (S.A.Cpoly - 1) * S.L2 = S.L2 ^ S.A.Cpoly := by
      rw [← pow_succ]; congr 1; omega
    have h3 : S.d2 ≤ S.d2 ^ S.A.Cpoly := le_self_pow₀ hd2.le (by omega)
    calc _ ≤ S.L2 ^ (S.A.Cpoly - 1) * S.L2 * S.d2 := h1
      _ = S.L2 ^ S.A.Cpoly * S.d2 := by rw [h2]
      _ ≤ S.L2 ^ S.A.Cpoly * S.d2 ^ S.A.Cpoly :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hgeo : ((26 / 25 : ℝ) ^ S.J)⁻¹ ≤ (((26 / 25 : ℝ) ^ (S.J - 1))⁻¹) := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hρ1 (by omega)
  have h1 : directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J ≤
      (S.d2 * S.L2) ^ S.A.Cpoly * (((26 / 25 : ℝ) ^ (S.J - 1))⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hpoly hgeo (by positivity) (by positivity)
  have h2 : (S.d2 * S.L2) ^ S.A.Cpoly * (((26 / 25 : ℝ) ^ (S.J - 1))⁻¹) ≤
      (S.d2 * S.L2) ^ S.A.Cpoly * ((((26 / 25 : ℝ) ^ (S.J - 1))⁻¹) + ((4 : ℝ) ^ S.J)⁻¹ +
        S.sched.startup h / h) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 ≤ ((4 : ℝ) ^ S.J)⁻¹ := by positivity
    have h3 : 0 ≤ S.sched.startup h / h := div_nonneg (S.sched.startup_pos hh).le hh.le
    linarith
  have h3 : S.eps h / (S.A.Cres * Real.log (S.Jval : ℝ)) ≤
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    exact mul_le_mul_of_nonneg_right hB.Cres_ge (by linarith)
  exact h1.trans (h2.trans (hwide.trans h3))


theorem lebesgueLog_J_le : lebesgueLog (S.J - 1) ≤ 16 * (S.c.C0 * S.L1) := by
  have h1 := S.sched.common.retainedCal_six_add_two_log_J_le
  have hJ1 := S.one_le_J_real
  have hJp : 1 ≤ S.J := by exact_mod_cast hJ1
  have hlog : Real.log (((S.J - 1 : ℕ) : ℝ)) ≤ Real.log (S.J : ℝ) := by
    by_cases h0 : S.J - 1 = 0
    · rw [h0]; simp; exact Real.log_nonneg hJ1
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
      exact_mod_cast Nat.sub_le _ _
  unfold lebesgueLog
  have : (6 : ℝ) + 2 * Real.log (S.J : ℝ) ≤ 16 * (S.c.C0 * S.sched.common.L1) := h1
  linarith

theorem six_le_lebesgueLog_J : 6 ≤ lebesgueLog (S.J - 1) := by
  unfold lebesgueLog
  have : 0 ≤ Real.log (((S.J - 1 : ℕ) : ℝ)) := Real.log_natCast_nonneg _
  linarith

/-- **`h L ≤ 8000/𝔏₂⁴`** for `L ≤ 8000 L_h` (`h L_h ≤ 𝔏₂⁻⁴`; the exact-score covariance bound is `7584 L_h`). -/
theorem h_mul_L_le {h L : ℝ} (hh : 0 < h) (hL : L ≤ 8000 * S.tol h) : h * L ≤ 8000 / S.L2 ^ 4 := by
  have h1 := S.sched.step_mul_tolerance_le hh
  have : h * L ≤ h * (8000 * S.tol h) := mul_le_mul_of_nonneg_left hL hh.le
  have e : h * (8000 * S.tol h) = 8000 * (h * S.tol h) := by ring
  have h2 : 8000 * (h * S.tol h) ≤ 8000 * (1 / S.L2 ^ 4) := by
    have : h * S.tol h ≤ 1 / S.L2 ^ 4 := h1
    linarith
  calc h * L ≤ _ := this
    _ = _ := e
    _ ≤ _ := h2
    _ = _ := by ring

theorem inv_L2_pow4_le : 1 / S.L2 ^ 4 ≤ 1 / (147460 : ℝ) ^ 4 := by
  have h1 := S.L2_ge_big
  have h2 : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- `h L ≤ 1/1000` for `L ≤ 8000 L_h`. -/
theorem h_mul_L_le_small {h L : ℝ} (hh : 0 < h) (hL : L ≤ 8000 * S.tol h) : h * L ≤ 1 / 1000 := by
  have h1 := S.h_mul_L_le hh hL
  have h2 := S.inv_L2_pow4_le
  have h3 : 8000 / S.L2 ^ 4 = 8000 * (1 / S.L2 ^ 4) := by ring
  have h4 : 8000 * (1 / S.L2 ^ 4) ≤ 8000 * (1 / (147460 : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h5 : 8000 * (1 / (147460 : ℝ) ^ 4) ≤ 1 / 1000 := by norm_num
  linarith

/-- **The remaining terms of `hsum`** are at most `ε_h/(2 C_est log J_val)`. -/
theorem rest_margin {h L : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) (hL0 : 0 ≤ L) (hL : L ≤ 8000 * S.tol h) :
    Real.exp h * S.epsN h + lebesgueLog (S.J - 1) * ((1 + Real.exp h) * S.epsN h + L *
        (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L))) +
      L * (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)) ≤
    S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have hεn0 := S.epsN_nonneg h
  have hhL' := S.h_mul_L_le_small hh hL
  have hΛ6 := S.six_le_lebesgueLog_J
  have hΛ16 := S.lebesgueLog_J_le
  have hh1 : h ≤ 1 := hhi.trans S.hC_le_one
  have hexp1 := exp_sub_one_le_three_mul hh.le hh1
  have he3 : Real.exp h ≤ 3 := by
    have := Real.exp_le_exp.2 hh1
    linarith [Real.exp_one_lt_d9]
  have hexp0 : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have hden : (1 : ℝ) / 2 ≤ 1 - 4 * h * L := by nlinarith
  have hden0 : 0 < 1 - 4 * h * L := by linarith
  set εe := S.epsN h with hεe
  set Dst := ((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L) with hDst
  have hnum : (Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe ≤ 19 * h * εe := by
    have h1 : (Real.exp h - 1) * εe ≤ 3 * h * εe := mul_le_mul_of_nonneg_right hexp1 hεn0
    have h2 : 4 * h * (1 + Real.exp h) * εe ≤ 16 * h * εe := by
      have : 4 * h * (1 + Real.exp h) ≤ 16 * h := by nlinarith
      exact mul_le_mul_of_nonneg_right this hεn0
    linarith
  have hnum0 : 0 ≤ (Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe := by
    have : 0 ≤ (Real.exp h - 1) * εe := mul_nonneg (by linarith) hεn0
    have : 0 ≤ 4 * h * (1 + Real.exp h) * εe := by positivity
    linarith
  have hD : Dst ≤ 38 * h * εe := by
    rw [hDst, div_le_iff₀ hden0]
    have : 38 * h * εe * (1 - 4 * h * L) ≥ 38 * h * εe * (1 / 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    nlinarith
  have hD0 : 0 ≤ Dst := div_nonneg hnum0 hden0.le
  have hLD : L * Dst ≤ εe := by
    have h1 : L * Dst ≤ L * (38 * h * εe) := mul_le_mul_of_nonneg_left hD hL0
    have h2 : L * (38 * h * εe) = 38 * (h * L) * εe := by ring
    have h3 : 38 * (h * L) * εe ≤ 38 * (1 / 1000) * εe :=
      mul_le_mul_of_nonneg_right (by linarith) hεn0
    nlinarith
  have hLD0 : 0 ≤ L * Dst := mul_nonneg hL0 hD0
  set Λ := lebesgueLog (S.J - 1) with hΛ
  have hsum : Real.exp h * εe + Λ * ((1 + Real.exp h) * εe + L * Dst) + L * Dst ≤ 6 * Λ * εe := by
    have h1 : Real.exp h * εe ≤ 3 * εe := mul_le_mul_of_nonneg_right he3 hεn0
    have h2 : (1 + Real.exp h) * εe + L * Dst ≤ 5 * εe := by
      have : (1 + Real.exp h) * εe ≤ 4 * εe := mul_le_mul_of_nonneg_right (by linarith) hεn0
      linarith
    have h3 : Λ * ((1 + Real.exp h) * εe + L * Dst) ≤ Λ * (5 * εe) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 4 * εe ≤ Λ * εe := mul_le_mul_of_nonneg_right (by linarith) hεn0
    nlinarith
  -- εe ≤ K_est ε/𝔏₂
  have hE := S.sched.retainedCal_E_le h
  have hεe' : εe ≤ S.A.Kest * (S.eps h / S.L2) := by
    rw [hεe]; unfold DirApproxSchedData.epsN
    exact mul_le_mul_of_nonneg_left hE S.A.Kest_nonneg
  have hL2 := S.L2_pos
  have hℓ2 := S.log_Jval_le
  have hKC := S.Kest_Cest_C0_le
  have hC0L := S.C0_le_L1
  have hC0 := S.c.one_le_C0
  have hL1 := S.L1_ge
  have hpow : S.L1 ^ 5 ≤ S.L2 := by
    have h8 := S.L1_pow_eight_le_L2
    have : S.L1 ^ 5 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  refine hsum.trans ?_
  rw [le_div_iff₀ (by positivity)]
  -- 6 Λ εe · (2 Cest ℓ) ≤ ε
  have hK0 := S.A.Kest_nonneg
  have step1 : 6 * Λ * εe ≤ 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) := by
    have : 6 * Λ ≤ 96 * (S.c.C0 * S.L1) := by linarith
    exact mul_le_mul this hεe' hεn0 (by positivity)
  have step2 : 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * Real.log (S.Jval : ℝ)) ≤
      96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * (2 * (S.c.C0 * S.L1 ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
  have step3 : 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * (2 * (S.c.C0 * S.L1 ^ 2))) =
      S.eps h * (384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 / S.L2) := by
    field_simp; ring
  have step4 : 384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 ≤ S.L2 := by
    have h1 : 384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 ≤
        384 * (S.L1 / 8) * (S.L1 / 64) * S.L1 ^ 3 := by
      have hA0 : 0 ≤ S.A.Kest * S.A.Cest * S.c.C0 := by positivity
      apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKC (by norm_num)) hC0L (by linarith)
        (by positivity)) le_rfl (by positivity) (by positivity)
    have h2 : 384 * (S.L1 / 8) * (S.L1 / 64) * S.L1 ^ 3 = (3 / 4) * S.L1 ^ 5 := by ring
    have h3 : (0 : ℝ) ≤ S.L1 ^ 5 := by positivity
    linarith
  calc 6 * Λ * εe * (2 * S.A.Cest * Real.log (S.Jval : ℝ))
      ≤ 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * Real.log (S.Jval : ℝ)) :=
        mul_le_mul_of_nonneg_right step1 (by positivity)
    _ ≤ _ := step2
    _ = _ := step3
    _ ≤ S.eps h * 1 := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        rw [div_le_one hL2]; exact step4
    _ = S.eps h := mul_one _


/-- **`hsum` of `dirRes_coarse_accepts_of_exact`.**  With `N + 1 = J`, `N_val + 1 = J_val`, the estimate error
`ε_e = K_est E_h` (`S.epsN h`), a Lipschitz constant `L ≤ 8000 L_h` (so `4 h L < 1`), and an exact-score residual `r`
at most the unweakened `prefactor J³ √d₁/(26/25)^J`:
`r + (e^h ε_e + Λ_I((1+e^h) ε_e + L D*)) + L D* ≤ ε_h/(C_est log J_val)`. -/
theorem hsum_of_prefactor (hB : DirApproxCompBounds S.A) {N Nv : ℕ} (hN : N + 1 = S.J)
    (hNv : Nv + 1 = S.Jval) {h L r : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) (hL0 : 0 ≤ L)
    (hL : L ≤ 8000 * S.tol h)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J) :
    r + (Real.exp h * S.epsN h + lebesgueLog N * ((1 + Real.exp h) * S.epsN h + L *
          (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)) ≤
      S.eps h / (S.A.Cest * Real.log ((Nv : ℝ) + 1)) := by
  have hN' : N = S.J - 1 := by omega
  have hNv' : ((Nv : ℝ) + 1) = (S.Jval : ℝ) := by exact_mod_cast hNv
  rw [hN', hNv']
  have h1 := S.panel_residual_margin hB hh hhi
  have h2 := S.rest_margin hh hhi hL0 hL
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have e : S.eps h / (S.A.Cest * Real.log (S.Jval : ℝ)) =
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) +
        S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
    field_simp; ring
  rw [e]
  linarith


set_option maxHeartbeats 1600000 in
/-- The nodal bound `V_b` of `dirRes_coarse_sound` (`hVb`) is at most `Ω_h` on coarse intervals `h_f < h ≤ h_c`:
with `W = 2 √(128 C(2) Q (12 L_h))`, `Q = 16 J³/𝔏₂`, the nodal data bound `B = W + 2E_c + ε_n`,
`e^{c_ρ} Λ_I B + W + 2E_c ≤ Ω_h`.  Needs `C_Ω ≥ 8` (from `C_Ω ≥ m_l + 4`, `m_l ≥ 4`) and the monotone lower bound
`32 √C(2) ≤ C_{𝔏₁}` (`DirApproxCompExtra`); `C₀` enters only through `C₀³ ≤ 𝔏₁²/4096` (`C0_sq_le`). -/
theorem Vb_le_Omega (hX : DirApproxCompExtra S.c) {h : ℝ} (hh : 0 < h) (hF : S.hF < h)
    (hhi : h ≤ S.hC) :
    Real.exp S.cρ * (lebesgueLog (S.J - 1) *
        ((2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
            (12 * S.tol h)) + 2 * S.Ec h) + S.epsN h)) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
        (12 * S.tol h)) + 2 * S.Ec h ≤
    S.sched.retainedCalOmega S.A.COmega h := by
  have hC2 := one_le_interpolationRemainderConstant_two
  set C2 := interpolationRemainderConstant 2 with hC2def
  set c2 := Real.sqrt C2 with hc2def
  have hc2 : 1 ≤ c2 := by
    rw [hc2def, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hC2
  have hc2sq : c2 * c2 = C2 := Real.mul_self_sqrt (by linarith)
  have hL2 := S.L2_pos
  have htol := S.tol_pos h
  set σ := Real.sqrt (S.tol h / S.L2) with hσdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσsq : σ * σ = S.tol h / S.L2 := Real.mul_self_sqrt (by positivity)
  have hJ1 := S.one_le_J_real
  have hJ := S.J_le
  have hC0 := S.c.one_le_C0
  have hL1 := S.L1_ge
  have hC0L := S.C0_le_L1
  have hC0sq := S.C0_sq_le
  -- Tq
  set Tq := 128 * C2 * coarseTrajectoryQ S.J S.L2 * (12 * S.tol h) with hTq
  have hTqe : Tq = 24576 * C2 * (S.J : ℝ) ^ 3 * (σ * σ) := by
    rw [hTq, hσsq]; unfold coarseTrajectoryQ; field_simp; ring
  have hJ3 : (1 : ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
  have hJ34 : (S.J : ℝ) ^ 3 ≤ (S.J : ℝ) ^ 4 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hTq0 : 0 ≤ Tq := by rw [hTqe]; positivity
  have hT12up : Real.sqrt Tq ≤ 157 * c2 * (S.J : ℝ) ^ 2 * σ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hTqe, ← hc2sq]
    have : (157 * c2 * (S.J : ℝ) ^ 2 * σ) ^ 2 = 24649 * (c2 * c2) * (S.J : ℝ) ^ 4 * (σ * σ) := by ring
    rw [this]
    have h0 : 0 ≤ c2 * c2 * (σ * σ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ34 h0, mul_nonneg h0 (by linarith : (0 : ℝ) ≤ (S.J : ℝ) ^ 3)]
  have hT12lo : 156 * σ ≤ Real.sqrt Tq := by
    apply Real.le_sqrt_of_sq_le
    rw [hTqe, ← hc2sq]
    have h0 : 0 ≤ σ * σ := by positivity
    have h1 : 1 ≤ c2 * c2 := by nlinarith
    have h2 : 1 * 1 * 1 ≤ (c2 * c2) * (S.J : ℝ) ^ 3 := by nlinarith
    nlinarith
  -- the ingredients
  set T12 := Real.sqrt Tq with hT12
  have hEc : S.Ec h ≤ σ := by
    have h1 := S.Ec_le_E hhi
    have h2 := S.E_le (h := h)
    have h3 : σ / S.L2 ≤ σ := by
      rw [div_le_iff₀ hL2]; nlinarith [S.L2_ge_one]
    exact h1.trans (h2.trans h3)
  have hEn : S.epsN h ≤ σ := S.epsN_le
  have hEc0 := S.Ec_nonneg h
  have hEn0 := S.epsN_nonneg h
  have hΛ := S.lebesgueLog_J_le
  have hΛ0 := S.six_le_lebesgueLog_J
  have hcρ : Real.exp S.cρ ≤ 3 := by
    have := Real.exp_le_exp.2 S.A.cRho_le_one
    linarith [Real.exp_one_lt_d9]
  have hcρ0 : 0 < Real.exp S.cρ := Real.exp_pos _
  -- B ≤ 2 W, V ≤ 98 C0 L1 W
  set W := 2 * T12 with hW
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hB : (W + 2 * S.Ec h) + S.epsN h ≤ 2 * W := by rw [hW]; linarith
  have hB0 : 0 ≤ (W + 2 * S.Ec h) + S.epsN h := by linarith
  have hV : Real.exp S.cρ * (lebesgueLog (S.J - 1) * ((W + 2 * S.Ec h) + S.epsN h)) + W + 2 * S.Ec h ≤
      98 * (S.c.C0 * S.L1) * W := by
    have h1 : lebesgueLog (S.J - 1) * ((W + 2 * S.Ec h) + S.epsN h) ≤ 16 * (S.c.C0 * S.L1) * (2 * W) :=
      mul_le_mul hΛ hB hB0 (by positivity)
    have h2 : Real.exp S.cρ * (lebesgueLog (S.J - 1) * ((W + 2 * S.Ec h) + S.epsN h)) ≤
        3 * (16 * (S.c.C0 * S.L1) * (2 * W)) :=
      mul_le_mul hcρ h1 (by linarith [mul_nonneg (by linarith [hΛ0] : (0:ℝ) ≤ lebesgueLog (S.J - 1)) hB0]) (by norm_num)
    have h3 : 1 ≤ S.c.C0 * S.L1 := by nlinarith
    have h4 : W ≤ (S.c.C0 * S.L1) * W := le_mul_of_one_le_left hW0 h3
    have h5 : 2 * S.Ec h ≤ W := by rw [hW]; linarith
    linarith
  have hWup : W ≤ 314 * c2 * (S.J : ℝ) ^ 2 * σ := by rw [hW]; linarith
  have hJ2 : (S.J : ℝ) ^ 2 ≤ 4 * (S.c.C0 * S.L1) ^ 2 := by
    have : (S.J : ℝ) ^ 2 ≤ (2 * (S.c.C0 * S.L1)) ^ 2 := pow_le_pow_left₀ (by linarith) hJ 2
    nlinarith
  have hV2 : 98 * (S.c.C0 * S.L1) * W ≤ 30.1 * c2 * S.L1 ^ 5 * σ := by
    have h1 : 98 * (S.c.C0 * S.L1) * W ≤ 98 * (S.c.C0 * S.L1) * (314 * c2 * (4 * (S.c.C0 * S.L1) ^ 2) * σ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc W ≤ 314 * c2 * (S.J : ℝ) ^ 2 * σ := hWup
        _ ≤ 314 * c2 * (4 * (S.c.C0 * S.L1) ^ 2) * σ := by
          apply mul_le_mul_of_nonneg_right _ hσ0.le
          exact mul_le_mul_of_nonneg_left hJ2 (by positivity)
    have h2 : 98 * (S.c.C0 * S.L1) * (314 * c2 * (4 * (S.c.C0 * S.L1) ^ 2) * σ) =
        123088 * c2 * σ * (S.c.C0 ^ 3) * S.L1 ^ 3 := by ring
    have h3 : S.c.C0 ^ 3 ≤ S.L1 ^ 2 / 4096 := by
      have : S.c.C0 ^ 3 = S.c.C0 * S.c.C0 ^ 2 := by ring
      rw [this]
      have h4 : S.c.C0 ^ 2 ≤ S.L1 / 64 := by nlinarith
      calc S.c.C0 * S.c.C0 ^ 2 ≤ (S.L1 / 64) * (S.L1 / 64) :=
            mul_le_mul hC0L h4 (by positivity) (by positivity)
        _ = _ := by ring
    have h5 : 123088 * c2 * σ * (S.c.C0 ^ 3) * S.L1 ^ 3 ≤ 123088 * c2 * σ * (S.L1 ^ 2 / 4096) * S.L1 ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : 123088 * c2 * σ * (S.L1 ^ 2 / 4096) * S.L1 ^ 3 = (123088 / 4096) * c2 * σ * S.L1 ^ 5 := by ring
    have h7 : (123088 / 4096 : ℝ) ≤ 30.1 := by norm_num
    have h8 : 0 ≤ c2 * σ * S.L1 ^ 5 := by positivity
    nlinarith
  -- Omega
  have hOm : S.sched.retainedCalOmega S.A.COmega h ≥ S.L1 ^ S.A.COmega * σ := by
    unfold ReferenceSchedule.retainedCalOmega
    simp only [hF, ↓reduceIte]
    have h1 : 0 ≤ h * Real.sqrt S.d2 := by positivity
    have h2 : 0 ≤ S.sched.retainedCalE h := S.sched.retainedCal_E_nonneg h
    have h3 : S.L1 ^ S.A.COmega * σ ≤ S.L1 ^ S.A.COmega * (σ + h * Real.sqrt S.d2 + S.sched.retainedCalE h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h3
  have hCO : 8 ≤ S.A.COmega := by
    have h1 := S.bounds.ml_ge
    have h2 := S.bounds.COmega_ge
    omega
  have hLO : S.L1 ^ 8 ≤ S.L1 ^ S.A.COmega := pow_le_pow_right₀ (by linarith) hCO
  have hL15 : 30.1 * c2 * S.L1 ^ 5 ≤ S.L1 ^ 8 := by
    have h1 : 32 * c2 ≤ S.L1 := by
      have := hX
      have h2 : S.c.CL1 ≤ S.L1 := S.CL1_le_L1
      unfold DirApproxCompExtra at this
      linarith
    have h2 : S.L1 ^ 3 ≥ S.L1 := by
      have hL1p : 1 ≤ S.L1 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hL1p (by linarith : (0 : ℝ) ≤ S.L1)
      nlinarith
    have h3 : 0 ≤ S.L1 ^ 5 := by positivity
    have : S.L1 ^ 8 = S.L1 ^ 3 * S.L1 ^ 5 := by ring
    rw [this]
    nlinarith
  have hfin : 30.1 * c2 * S.L1 ^ 5 * σ ≤ S.L1 ^ S.A.COmega * σ := by
    have := mul_le_mul_of_nonneg_right (hL15.trans hLO) hσ0.le
    exact this
  have hVfull : Real.exp S.cρ * (lebesgueLog (S.J - 1) * ((2 * T12 + 2 * S.Ec h) + S.epsN h)) +
      2 * T12 + 2 * S.Ec h ≤ S.sched.retainedCalOmega S.A.COmega h := by
    have : Real.exp S.cρ * (lebesgueLog (S.J - 1) * ((W + 2 * S.Ec h) + S.epsN h)) + W + 2 * S.Ec h ≤
        S.sched.retainedCalOmega S.A.COmega h := by linarith
    exact this
  exact hVfull


/-- **`hgrid` at `J_val` for the actual nodal bound `V_b`** (coarse intervals `h_f < h ≤ h_c`):
`C_grid J log(2 + C_grid J V_b/ε_h) ≤ J_val` with `V_b` the expression of `Vb_le_Omega`. -/
theorem hgrid_coarse (hX : DirApproxCompExtra S.c) {h : ℝ} (hh : 0 < h) (hF : S.hF < h)
    (hhi : h ≤ S.hC) :
    S.A.Cgrid * (S.J : ℝ) * Real.log (2 + S.A.Cgrid * (S.J : ℝ) *
      (Real.exp S.cρ * (lebesgueLog (S.J - 1) *
        ((2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
            (12 * S.tol h)) + 2 * S.Ec h) + S.epsN h)) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
        (12 * S.tol h)) + 2 * S.Ec h) / S.eps h) ≤ S.Jval := by
  have hV := S.Vb_le_Omega hX hh hF hhi
  have hEc0 := S.Ec_nonneg h
  have hEn0 := S.epsN_nonneg h
  have hΛ0 := S.six_le_lebesgueLog_J
  refine S.grid_of_le_Omega hh hhi ?_ hV
  have h1 : 0 ≤ Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
      (12 * S.tol h)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ S.J S.L2 *
            (12 * S.tol h)) + 2 * S.Ec h) + S.epsN h := by linarith
  have h3 : 0 ≤ lebesgueLog (S.J - 1) := by linarith
  have h4 := Real.exp_pos S.cρ
  have := mul_nonneg h4.le (mul_nonneg h3 h2)
  linarith


/-- The cache error `E_c` of the starting test is at most the estimate error allowance `K_est E_h` (`K_est ≥ 1`). -/
theorem Ec_le_epsN (hK : 1 ≤ S.A.Kest) {h : ℝ} (hhi : h ≤ S.hC) : S.Ec h ≤ S.epsN h := by
  have h1 := S.Ec_le_E hhi
  have h2 : S.E h ≤ S.A.Kest * S.E h := by
    have := S.sched.retainedCal_E_nonneg h
    show S.sched.retainedCalE h ≤ S.A.Kest * S.sched.retainedCalE h
    nlinarith
  exact h1.trans h2

end DirApproxSchedData
end SqrtDiffusion.Parameters
