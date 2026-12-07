import SqrtDiffusion.Parameters.DirApproxCompTests

/-! # The lower-order hypotheses of the `κ` margins, under `eq:schedule` (task 1 of `T5-side-family.md`)

For `S : DirApproxSchedData` and a coarse step `h_f ≤ h ≤ h_c` (`0 < h`), with `L = L_h`:

* `L2_ge_side`: `𝔏₂ ≥ 418560` (`𝔏₂ ≥ 𝔏₁⁸`, `𝔏₁ ≥ 104`); `tol_ge_ten_thousand`: `L_h ≥ 10⁴`;
* `epsAllow h = max (E_c) (K_est E_h)`, the error allowance of the cache and of the nodes, satisfies `40 ε ≤ √L`;
* `rDom_aux`: for the displacement `r = (6 + 10 C_* e^{c_ρ} J²) h ε` of the auxiliary points and every `L_acc ≤ 44 κ L`,
  `κ ≤ 1/64`: `20 · (3 max(1, L_acc) · r) ≤ √L` (in fact `≲ √L 𝔏₂⁻³`);
* `transfer_le`: the Euler transfer term `108 L (h E_c)² + 54 h E_c √L` of `dirDom_jeffreys_exact_euler` is at most `1/(4𝔏₂)`;
* `jc_le`: for `κ_mix ≤ 1`, `j₀ + (Euler transfer) ≤ 2/𝔏₂`, which is the `jeffreys` margin `2/b` of `RhoGood`;
* `guard_hDlower`, `guard_hcut`: the guards of the executed tests at the side family
  `(θ_h, D_h) = (1/192, (17 + 1/32)·16 d₁)` (exponent after the shift of the exact `(1/32, 16 d₁)`), with anchor radius
  `R² = 𝔡₂` and the conditioning scale `D = 12 𝔡₂`.

All of these are consequences of the existing calibration; nothing is added to `DirApproxSchedData`. -/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `𝔏₂ ≥ 418560`. -/
theorem L2_ge_side : 418560 ≤ S.L2 := by
  have h1 := S.L1_ge
  have h2 := S.L1_pow_eight_le_L2
  have h3 : (104 : ℝ) ^ 8 ≤ S.L1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
  have : (418560 : ℝ) ≤ 104 ^ 8 := by norm_num
  linarith

theorem tol_ge_ten_thousand {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    10 ^ 4 ≤ S.tol h := by
  have h1 := S.tol_ge_L2_cube hh hlo hhi
  have h2 := S.L2_ge_side
  have h3 : (418560 : ℝ) ^ 3 ≤ S.L2 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  have : (10 : ℝ) ^ 4 ≤ 418560 ^ 3 := by norm_num
  linarith

/-- The error allowance of the cache and of the nodal estimates (one number, as in `dirDom_rhoGoodG_of_computed`). -/
def epsAllow (h : ℝ) : ℝ := max (S.Ec h) (S.epsN h)

theorem epsAllow_nonneg (h : ℝ) : 0 ≤ S.epsAllow h :=
  (S.Ec_nonneg h).trans (le_max_left _ _)

theorem epsAllow_le_sigma {h : ℝ} (hhi : h ≤ S.hC) :
    S.epsAllow h ≤ Real.sqrt (S.tol h / S.L2) := by
  have hL2 := S.L2_ge_side
  have h1 := S.Ec_le hhi
  have h2 := S.epsN_le (h := h)
  have hσ0 : 0 ≤ Real.sqrt (S.tol h / S.L2) := Real.sqrt_nonneg _
  have h3 : S.Ec h ≤ Real.sqrt (S.tol h / S.L2) := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact max_le h3 h2

theorem forty_epsAllow_le {h : ℝ} (hhi : h ≤ S.hC) :
    40 * S.epsAllow h ≤ Real.sqrt (S.tol h) := by
  have hL2 := S.L2_ge_side
  have ht := S.sched.tolerance_pos h
  have h1 := S.epsAllow_le_sigma hhi
  have h2 : Real.sqrt (S.tol h / S.L2) ≤ Real.sqrt (S.tol h) / 40 := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt ht.le]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

/-- `C_* J² ≤ 𝔏₂`: from `B(C_*) J³ ≤ 𝔏₂` and `C_* ≤ B(C_*)`. -/
theorem Cstar_J_le {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    S.X.Cstar * (S.J : ℝ) ^ 2 ≤ S.L2 := by
  have p := S.scale hlo hhi
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have hB := (coarseTrajectoryB_terms hC0).2.1
  have hA := coarseTrajectoryA_ge
  have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : S.X.Cstar ≤ coarseTrajectoryB S.X.Cstar := by
    have : 1 ≤ 3 * Real.sqrt 3 * coarseTrajectoryA := by nlinarith
    nlinarith
  have hJ : (2 : ℝ) ≤ S.J := by exact_mod_cast p.nodes
  have h2 : S.X.Cstar * (S.J : ℝ) ^ 2 ≤ coarseTrajectoryB S.X.Cstar * (S.J : ℝ) ^ 3 := by
    have : (S.J : ℝ) ^ 2 ≤ (S.J : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hB0 : 0 ≤ coarseTrajectoryB S.X.Cstar := hC0.trans h1
    calc S.X.Cstar * (S.J : ℝ) ^ 2 ≤ coarseTrajectoryB S.X.Cstar * (S.J : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this hB0
  exact h2.trans p.budget

/-- **The displacement of the auxiliary points against `√L`.**  With `r = (6 + 10 C_* e^{c_ρ} J²) h ε` and every
`L_acc ≤ 44 κ L`, `κ ≤ 1/64`: `20 · 3 max(1, L_acc) r ≤ √L`. -/
theorem rDom_aux {h Lacc : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hκ : S.X.κ ≤ 1 / 64) (hLacc : Lacc ≤ 44 * (S.X.κ * S.tol h)) :
    20 * (3 * max 1 Lacc *
      ((6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h)) ≤
      Real.sqrt (S.tol h) := by
  have hL2 := S.L2_ge_side
  have ht := S.tol_ge_ten_thousand hh hlo hhi
  have htpos : 0 < S.tol h := by linarith
  have hCJ := S.Cstar_J_le hlo hhi
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have hε0 := S.epsAllow_nonneg h
  have hεσ := S.epsAllow_le_sigma hhi
  have hhL : h * S.tol h = 1 / S.L2 ^ 4 := S.sched.step_mul_tolerance_eq hh hlo
  have hκ0 := S.X.κ_pos
  -- exp c_ρ ≤ 3
  have he : Real.exp S.cρ ≤ 3 := by
    have h1 : Real.exp S.cρ ≤ Real.exp 1 := Real.exp_le_exp.mpr S.A.cRho_le_one
    linarith [Real.exp_one_lt_d9]
  have he0 : 0 < Real.exp S.cρ := Real.exp_pos _
  -- Q ≤ 36 𝔏₂
  have hQ : 6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 ≤ 36 * S.L2 := by
    have h1 : 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 ≤ 30 * (S.X.Cstar * (S.J : ℝ) ^ 2) := by
      have : 0 ≤ S.X.Cstar * (S.J : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have hQ0 : 0 ≤ 6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 := by positivity
  -- A ≤ 3 L
  have hmax : max 1 Lacc ≤ S.tol h := by
    refine max_le (by linarith) ?_
    nlinarith
  have hA0 : 0 ≤ 3 * max 1 Lacc := by have := le_max_left 1 Lacc; positivity
  have hA : 3 * max 1 Lacc ≤ 3 * S.tol h := by linarith
  set L := S.tol h with hLdef
  set σ := Real.sqrt (L / S.L2) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hr : (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h ≤ 36 * S.L2 * h * σ := by
    have h1 : h * S.epsAllow h ≤ h * σ := mul_le_mul_of_nonneg_left hεσ hh.le
    calc _ = (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * (h * S.epsAllow h) := by ring
      _ ≤ (36 * S.L2) * (h * σ) := mul_le_mul hQ h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hr0 : 0 ≤ (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h := by positivity
  -- A r ≤ 108 σ / 𝔏₂³
  have hAr : 3 * max 1 Lacc *
      ((6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h) ≤ 108 * σ / S.L2 ^ 3 := by
    calc _ ≤ (3 * L) * (36 * S.L2 * h * σ) := mul_le_mul hA hr hr0 (by positivity)
      _ = 108 * S.L2 * (h * L) * σ := by ring
      _ = 108 * σ / S.L2 ^ 3 := by rw [hhL]; field_simp
  have hL23 : 2160 ≤ S.L2 ^ 3 := by
    have : (418560 : ℝ) ^ 3 ≤ S.L2 ^ 3 := pow_le_pow_left₀ (by norm_num) hL2 3
    have : (2160 : ℝ) ≤ 418560 ^ 3 := by norm_num
    linarith
  have hσ' : σ ≤ Real.sqrt L / 40 := by
    rw [hσ, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt htpos.le]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hfin : 20 * (108 * σ / S.L2 ^ 3) ≤ σ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The Euler transfer term** of `dirDom_jeffreys_exact_euler`, `108 L (h E_c)² + 54 h E_c √L`, is at most `1/(4𝔏₂)`. -/
theorem transfer_le {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    108 * S.tol h * (h * S.Ec h) ^ 2 + 54 * h * S.Ec h * Real.sqrt (S.tol h) ≤ 1 / (4 * S.L2) := by
  have hL2 := S.L2_ge_side
  have ht := S.sched.tolerance_pos h
  have hhL : h * S.tol h = 1 / S.L2 ^ 4 := S.sched.step_mul_tolerance_eq hh hlo
  have hE0 := S.Ec_nonneg h
  have hE := S.Ec_le hhi
  set L := S.tol h with hLdef
  set E := S.Ec h with hEdef
  have hL2pos : 0 < S.L2 := by linarith
  -- E² ≤ L / 𝔏₂³
  have hE2 : E ^ 2 ≤ L / S.L2 ^ 3 := by
    have h1 : E ^ 2 ≤ (Real.sqrt (L / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    have h2 : (Real.sqrt (L / S.L2) / S.L2) ^ 2 = L / S.L2 ^ 3 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    linarith
  have hhE2 : (h * E) ^ 2 * L ≤ 1 / S.L2 ^ 11 := by
    have h1 : (h * E) ^ 2 * L = h ^ 2 * E ^ 2 * L := by ring
    have h2 : h ^ 2 * E ^ 2 * L ≤ h ^ 2 * (L / S.L2 ^ 3) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 (by positivity)) ht.le
    have h3 : h ^ 2 * (L / S.L2 ^ 3) * L = (h * L) ^ 2 / S.L2 ^ 3 := by ring
    have h4 : (h * L) ^ 2 / S.L2 ^ 3 = 1 / S.L2 ^ 11 := by rw [hhL]; field_simp
    linarith
  -- term 1
  have hterm1 : 108 * L * (h * E) ^ 2 ≤ 108 / S.L2 ^ 11 := by
    have : L * (h * E) ^ 2 ≤ 1 / S.L2 ^ 11 := by nlinarith
    calc 108 * L * (h * E) ^ 2 = 108 * (L * (h * E) ^ 2) := by ring
      _ ≤ 108 * (1 / S.L2 ^ 11) := by linarith
      _ = _ := by ring
  -- term 2: x = h E √L, x² = (hE)² L ≤ 1/L2^11 ≤ (1/L2^5)²
  have hx0 : 0 ≤ h * E * Real.sqrt L := by positivity
  have hx2 : (h * E * Real.sqrt L) ^ 2 ≤ (1 / S.L2 ^ 5) ^ 2 := by
    have h1 : (h * E * Real.sqrt L) ^ 2 = (h * E) ^ 2 * L := by
      rw [mul_pow, Real.sq_sqrt ht.le]
    have h2 : 1 / S.L2 ^ 11 ≤ (1 / S.L2 ^ 5) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    linarith
  have hx : h * E * Real.sqrt L ≤ 1 / S.L2 ^ 5 :=
    le_of_sq_le_sq hx2 (by positivity)
  -- sum
  have hL5 : 648 * S.L2 ^ 0 ≤ S.L2 ^ 4 := by
    have : (418560 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    have : (648 : ℝ) ≤ 418560 ^ 4 := by norm_num
    simpa using (by linarith : (648 : ℝ) ≤ S.L2 ^ 4)
  have h11 : 1 / S.L2 ^ 11 ≤ 1 / S.L2 ^ 5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsum : 108 * L * (h * E) ^ 2 + 54 * h * E * Real.sqrt L ≤ 162 / S.L2 ^ 5 := by
    have : 108 / S.L2 ^ 11 ≤ 108 / S.L2 ^ 5 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div 108 (S.L2 ^ 5)]
      exact mul_le_mul_of_nonneg_left h11 (by norm_num)
    have h54 : 54 * (h * E * Real.sqrt L) ≤ 54 * (1 / S.L2 ^ 5) := by linarith
    have e : 54 * h * E * Real.sqrt L = 54 * (h * E * Real.sqrt L) := by ring
    rw [e]
    have e2 : 162 / S.L2 ^ 5 = 108 / S.L2 ^ 5 + 54 * (1 / S.L2 ^ 5) := by ring
    rw [e2]
    linarith
  have hfin : 162 / S.L2 ^ 5 ≤ 1 / (4 * S.L2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (648 : ℝ) ≤ S.L2 ^ 4 := by simpa using hL5
    have h5 : S.L2 ^ 5 = S.L2 * S.L2 ^ 4 := by ring
    nlinarith
  calc 108 * L * (h * E) ^ 2 + 54 * h * E * Real.sqrt L ≤ 162 / S.L2 ^ 5 := hsum
    _ ≤ _ := hfin

/-- **The `jeffreys` margin of `RhoGood`**: for `κ_mix ≤ 1`, `j₀ + (Euler transfer) ≤ 2/𝔏₂`. -/
theorem jc_le (hκmix : S.X.κmix ≤ 1) {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    S.j0 h + (108 * S.tol h * (h * S.Ec h) ^ 2 + 54 * h * S.Ec h * Real.sqrt (S.tol h)) ≤
      2 / S.L2 := by
  have hL2 := S.L2_pos
  have h1 := S.mixed_source_le hh hhi
  have h2 := S.transfer_le hh hlo hhi
  have h3 : S.X.κmix * (1 / S.L2) ≤ 1 * (1 / S.L2) :=
    mul_le_mul_of_nonneg_right hκmix (by positivity)
  unfold DirApproxSchedData.j0
  have e : 2 / S.L2 = 1 * (1 / S.L2) + 1 / (2 * S.L2) + 1 / (4 * S.L2) + 1 / (4 * S.L2) := by
    field_simp; ring
  linarith

/-! ### The guards of the executed tests at the side family `(1/192, (17 + 1/32)·16 d₁)` -/

/-- The level of the computed-point side family obtained from the exact-point moment `(1/32, 16 d₁)` by the shift. -/
def sideLevelD (d1 : ℝ) : ℝ := (17 + 1 / 32) * (16 * d1)

theorem sideLevelD_le (d1 : ℝ) (hd : 0 ≤ d1) : sideLevelD d1 ≤ 273 * d1 := by
  unfold sideLevelD; nlinarith

/-- `hDlower : 2K/c ≤ D` at `(c, K) = (1/192, (17 + 1/32)·16 d₁)`, `D = 12 𝔡₂`. -/
theorem guard_hDlower : 2 * sideLevelD S.d1 / (1 / 192) ≤ 12 * S.d2 := by
  have hL2 := S.L2_ge_side
  have hd := S.d1_pos
  rw [S.d2_eq]
  unfold sideLevelD
  have : 2 * ((17 + 1 / 32) * (16 * S.d1)) / (1 / 192) = 104640 * S.d1 := by ring
  rw [this]
  nlinarith

/-- `hcut : 8K/c ≤ R²` at `(c, K) = (1/192, (17 + 1/32)·16 d₁)`, `R² = 𝔡₂`. -/
theorem guard_hcut : 8 * sideLevelD S.d1 / (1 / 192) ≤ S.d2 := by
  have hL2 := S.L2_ge_side
  have hd := S.d1_pos
  rw [S.d2_eq]
  unfold sideLevelD
  have : 8 * ((17 + 1 / 32) * (16 * S.d1)) / (1 / 192) = 418560 * S.d1 := by ring
  rw [this]
  nlinarith

/-! ### The shift guards at the side family `(1/192, (17 + 1/32)·16 d₁)` and displacement `r` -/

/-- `6 + 10 C_* e^{c_ρ} J² ≤ 36 𝔏₂`. -/
theorem Qc_le {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 ≤ 36 * S.L2 := by
  have hL2 := S.L2_ge_side
  have hCJ := S.Cstar_J_le hlo hhi
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have he : Real.exp S.cρ ≤ 3 := by
    have h1 : Real.exp S.cρ ≤ Real.exp 1 := Real.exp_le_exp.mpr S.A.cRho_le_one
    linarith [Real.exp_one_lt_d9]
  have h1 : 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 ≤ 30 * (S.X.Cstar * (S.J : ℝ) ^ 2) := by
    have : 0 ≤ S.X.Cstar * (S.J : ℝ) ^ 2 := by positivity
    nlinarith
  nlinarith

/-- `ε ≤ 𝔏₂ E_h` for the error allowance (`E_c ≤ E_h`, `K_est ≤ 𝔏₁ ≤ 𝔏₂`). -/
theorem epsAllow_le_L2_mul_E {h : ℝ} (hhi : h ≤ S.hC) : S.epsAllow h ≤ S.L2 * S.E h := by
  have hL2 := S.L2_ge_side
  have hE0 := S.sched.retainedCal_E_nonneg h
  have h1 : S.Ec h ≤ S.L2 * S.E h := by
    have := S.Ec_le_E hhi
    nlinarith
  have h2 : S.epsN h ≤ S.L2 * S.E h := by
    have hK : S.A.Kest ≤ S.L1 := S.bounds.Kest_le.trans S.Kl_le_L1
    unfold DirApproxSchedData.epsN
    exact mul_le_mul (hK.trans S.L1_le_L2) le_rfl hE0 (by linarith)
  exact max_le h1 h2

/-- **`h ε √𝔡₂ ≤ 𝔏₂⁻⁵`**: `(h ε √𝔡₂)² ≤ 𝔏₂² h² E_h² 𝔡₂ = c_a (η h 𝔡₂)(h L_h) ≤ 𝔏₂⁻¹¹`. -/
theorem h_eps_R_le {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    h * S.epsAllow h * Real.sqrt S.d2 ≤ 1 / S.L2 ^ 5 := by
  have hL2 := S.L2_ge_side
  have hL2pos : 0 < S.L2 := by linarith
  have ht := S.sched.tolerance_pos h
  have hε0 := S.epsAllow_nonneg h
  have hεE := S.epsAllow_le_L2_mul_E hhi
  have hE0 := S.sched.retainedCal_E_nonneg h
  have hEsq := S.sched.retainedCal_E_sq h
  have hηhd := S.sched.retainedCal_eta_mul_h_mul_d2_le hhi
  have hhL : h * S.tol h = 1 / S.L2 ^ 4 := S.sched.step_mul_tolerance_eq hh hlo
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hη0 := S.sched.eta_pos
  have hd2 := S.d2_pos
  have hd2' : Real.sqrt S.d2 ^ 2 = S.d2 := Real.sq_sqrt hd2.le
  have hsq : (h * S.epsAllow h * Real.sqrt S.d2) ^ 2 ≤ (1 / S.L2 ^ 5) ^ 2 := by
    have h1 : (h * S.epsAllow h * Real.sqrt S.d2) ^ 2 = h ^ 2 * S.epsAllow h ^ 2 * S.d2 := by
      rw [mul_pow, mul_pow, hd2']
    have h2 : S.epsAllow h ^ 2 ≤ (S.L2 * S.E h) ^ 2 := pow_le_pow_left₀ hε0 hεE 2
    have h3 : (S.L2 * S.E h) ^ 2 = S.c.ca * S.eta * S.tol h := by
      rw [mul_pow]
      have : S.E h ^ 2 = S.c.ca * S.eta * S.tol h / S.L2 ^ 2 := hEsq
      rw [this]; field_simp
    have h4 : h ^ 2 * S.epsAllow h ^ 2 * S.d2 ≤ S.c.ca * ((S.eta * h * S.d2) * (h * S.tol h)) := by
      calc h ^ 2 * S.epsAllow h ^ 2 * S.d2 ≤ h ^ 2 * (S.c.ca * S.eta * S.tol h) * S.d2 := by
            rw [← h3]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hd2.le
        _ = _ := by ring
    have h5 : S.c.ca * ((S.eta * h * S.d2) * (h * S.tol h)) ≤ 1 * ((1 / S.L2 ^ 7) * (1 / S.L2 ^ 4)) := by
      rw [hhL]
      have h6 : (S.eta * h * S.d2) * (1 / S.L2 ^ 4) ≤ (1 / S.L2 ^ 7) * (1 / S.L2 ^ 4) :=
        mul_le_mul_of_nonneg_right hηhd (by positivity)
      have h7 : 0 ≤ (S.eta * h * S.d2) * (1 / S.L2 ^ 4) := by positivity
      nlinarith
    have h8 : 1 * ((1 / S.L2 ^ 7) * (1 / S.L2 ^ 4)) ≤ (1 / S.L2 ^ 5) ^ 2 := by
      have e1 : (1 / S.L2 ^ 7) * (1 / S.L2 ^ 4) = 1 / S.L2 ^ 11 := by field_simp
      rw [one_mul, e1, div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

theorem side_hK : 1 ≤ sideLevelD S.d1 := by
  have := S.sched.common.one_lt_d1
  unfold sideLevelD; nlinarith

theorem side_hKR : sideLevelD S.d1 ≤ Real.sqrt S.d2 ^ 2 := by
  have hL2 := S.L2_ge_side
  have hd := S.d1_pos
  rw [Real.sq_sqrt S.d2_pos.le, S.d2_eq]
  unfold sideLevelD
  nlinarith

theorem side_hradius :
    sideLevelD S.d1 + 1 + Real.log (4 / (1 / 192)) ≤ (1 / 192) * Real.sqrt S.d2 ^ 2 / 2 := by
  have hL2 := S.L2_ge_side
  have hd1 := S.sched.common.one_lt_d1
  rw [Real.sq_sqrt S.d2_pos.le, S.d2_eq]
  have hlog : Real.log (4 / (1 / 192)) ≤ 767 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / (1 / 192) by norm_num)
    norm_num at this ⊢
    linarith
  unfold sideLevelD
  nlinarith

/-- `1/442368 ≤ eulerTiltCommonRadius (1/192)` (`= min 1 (min (c/2304) (√c/768))`). -/
theorem commonRadius_ge : (1 / 442368 : ℝ) ≤ eulerTiltCommonRadius (1 / 192) := by
  unfold eulerTiltCommonRadius
  refine le_min (by norm_num) (le_min (by norm_num) ?_)
  have h : (768 : ℝ) / 442368 ≤ Real.sqrt (1 / 192) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- **The guard `r R ≤ min (log 2) (eulerTiltCommonRadius c)`** of the shift at the side family, for the displacement
`r = (6 + 10 C_* e^{c_ρ} J²) h ε` of the auxiliary points and `R = √𝔡₂`. -/
theorem side_hrR {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h * Real.sqrt S.d2 ≤
      min (Real.log 2) (eulerTiltCommonRadius (1 / 192)) := by
  have hL2 := S.L2_ge_side
  have hQ := S.Qc_le hlo hhi
  have hQ0 : 0 ≤ 6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 := by
    have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
    positivity
  have hR := S.h_eps_R_le hh hlo hhi
  have hR0 : 0 ≤ h * S.epsAllow h * Real.sqrt S.d2 := by
    have := S.epsAllow_nonneg h
    positivity
  have h1 : (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h * Real.sqrt S.d2 ≤
      36 * S.L2 * (1 / S.L2 ^ 5) := by
    calc _ = (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * (h * S.epsAllow h * Real.sqrt S.d2) := by ring
      _ ≤ (36 * S.L2) * (1 / S.L2 ^ 5) := mul_le_mul hQ hR hR0 (by positivity)
  have h2 : 36 * S.L2 * (1 / S.L2 ^ 5) ≤ 1 / 442368 := by
    have e : 36 * S.L2 * (1 / S.L2 ^ 5) = 36 / S.L2 ^ 4 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (418560 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    have : (36 * 442368 : ℝ) ≤ 418560 ^ 4 := by norm_num
    nlinarith
  refine le_min ?_ (h1.trans (h2.trans commonRadius_ge))
  refine h1.trans (h2.trans ?_)
  have := Real.log_two_gt_d9
  linarith

/-- **The guard `r²/c ≤ 1`** of the shift at the side family. -/
theorem side_hrq {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    ((6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h) ^ 2 / (1 / 192) ≤ 1 := by
  have hrR := S.side_hrR hh hlo hhi
  have hd1 : 1 ≤ Real.sqrt S.d2 := by
    have h1 := S.sched.common.one_lt_d1
    have h2 := S.one_lt_L2
    refine Real.one_le_sqrt.mpr ?_
    rw [S.d2_eq]; nlinarith
  have hr0 : 0 ≤ (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h := by
    have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
    have := S.epsAllow_nonneg h
    positivity
  have h1 : (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h ≤
      min (Real.log 2) (eulerTiltCommonRadius (1 / 192)) := by
    refine le_trans ?_ hrR
    nlinarith
  have h2 : min (Real.log 2) (eulerTiltCommonRadius (1 / 192)) ≤ 1 / 442368 := by
    refine (min_le_right _ _).trans ?_
    unfold eulerTiltCommonRadius
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    norm_num
  have h3 := h1.trans h2
  rw [div_div_eq_mul_div, div_one]
  nlinarith

end DirApproxSchedData

end SqrtDiffusion.Parameters
