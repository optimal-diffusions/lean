import SqrtDiffusion.Parameters.DirApproxV3BndScales
import SqrtDiffusion.Parameters.ReservationLogBounds

/-! # The predictor-side premises of `prop:guiding-trajectory` on a boundary interval

`prop:guiding-trajectory` (`reverse_sde_guiding_trajectory.tex`) is not in Lean.  Its predictor-side premises are the
numerical relations (`eq:guiding-radius`, the clipping requirements of part (ii)) between the predictor data
`(K₀, ε_res, L)`, the moment order `p = 𝔏₁`, the anchor radius `R² = d₂`, the strength `η_b = 1/2` and the clipping radius
`R_b = C_clip ε_b`.  `BndGuidingFacts` records, with explicit constants (so that the absolute constants `C`, `c` of the
proposition are free), what the schedule gives on a boundary interval `0 < h ≤ h_f`, for a predictor with residual
`ε_res ≤ 4 E_b`, starting moment level `K₀` with `1 ≤ K₀ ≤ C_m d₁`, covariance bound `L = 1 + D d₁`:

* `radius`: `K₀ + ε_res² + 𝔏₁ log(e d₂) ≤ (C_m + 20) d₂/𝔏₁` (so `R² = d₂ ≥ C[K₀ + ε_res² + p log(eR²)]` as soon as
  `C (C_m + 20) ≤ 𝔏₁`);
* `strength`: `η_b h p R² = h 𝔏₁ d₂/2 ≤ 1/(2𝔏₂³)`;
* `clip`: `ε_res + √(η_b h p) L ≤ 5 E_b = 5 ε_b/𝔏₂`, so `R_b ≥ C[ε_res + √(η_b h p) L]` as soon as `5 C ≤ 𝔏₂ C_clip`;
* `noise`: `√(η_b h p) L ≤ E_b = ε_b/𝔏₂ ≪ ε_b`;
* `clip_sq`: `R_b² h/η_b ≤ C_clip²/𝔏₂⁴`.

Everything here is scalar arithmetic over `DirApproxSchedData`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- The covariance bound of the boundary predictor, `L = 1 + D d₁`. -/
def bndLcov : ℝ := 1 + fineLocalCovConstant S.X.cm S.X.Cm * S.d1

/-- The starting moment level of the boundary predictor, `K₀ = C_m d₁`. -/
def bndK0 : ℝ := S.X.Cm * S.d1

/-- The Gaussian variation term `√(η_b h p) L` with `η_b = 1/2`, `p = 𝔏₁`. -/
def bndNoise (h : ℝ) : ℝ := Real.sqrt ((1 / 2) * h * S.L1) * S.bndLcov

theorem one_le_bndLcov : 1 ≤ S.bndLcov := by
  have hD := Algorithm.Execution.fineLocalCovConstant_nonneg S.X.cm_pos S.X.Cm_ge
  have hd := S.d1_pos
  unfold bndLcov
  nlinarith [mul_nonneg hD hd.le]

theorem one_le_bndK0 : 1 ≤ S.bndK0 := by
  have hd : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hC := S.X.Cm_ge
  unfold bndK0
  nlinarith

theorem bndLcov_le : S.bndLcov ≤ 2 * S.L1 * S.d1 := by
  have hD := S.locD_le
  have hd := S.d1_pos
  have hL1 : 1 ≤ S.L1 := S.sched.common.one_lt_L1.le
  have hd1L := S.sched.retainedCal_n0_add_L1_le_d1
  have hn0 := S.sched.retainedCal_one_le_n0_add_L1
  unfold bndLcov
  have h1 : 1 ≤ S.d1 := by linarith
  have h2 : fineLocalCovConstant S.X.cm S.X.Cm * S.d1 ≤ S.L1 * S.d1 :=
    mul_le_mul_of_nonneg_right hD hd.le
  nlinarith

/-- `d₁ ≥ 𝔏₁`. -/
theorem L1_le_d1 : S.L1 ≤ S.d1 := by
  have h := S.sched.retainedCal_n0_add_L1_le_d1
  have hn := S.sched.n0_pos
  linarith

/-- The Gaussian variation term is at most `E_b = ε_b/𝔏₂` (so it is `≪ ε_b`). -/
theorem bndNoise_le {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) : S.bndNoise h ≤ S.bndE := by
  have hd := S.d1_pos
  have hL1 : 1 ≤ S.L1 := S.sched.common.one_lt_L1.le
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hL13 : S.L1 ^ 3 ≤ S.L2 := S.L1_pow_le_L2 (m := 3) (by have := S.CL2_ge_eight; omega)
  have hhd := S.h_mul_d1_le hf
  have hL := S.bndLcov_le
  have hL1c := S.one_le_bndLcov
  have hnn : 0 ≤ (1 / 2) * h * S.L1 := by positivity
  unfold bndNoise
  apply (sq_le_sq₀ (by positivity) S.bndE_nonneg).mp
  rw [mul_pow, Real.sq_sqrt hnn, S.bndE_sq]
  -- (h L₁/2) L² ≤ (h L₁/2)(2 L₁ d₁)² ≤ 2 L₁³ d₁ (h d₁) ≤ d₁/(2𝔏₂)
  have h1 : S.bndLcov ^ 2 ≤ (2 * S.L1 * S.d1) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  have h2 : (1 / 2) * h * S.L1 * S.bndLcov ^ 2 ≤ (1 / 2) * h * S.L1 * (2 * S.L1 * S.d1) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hnn
  have h3 : (1 / 2) * h * S.L1 * (2 * S.L1 * S.d1) ^ 2 = 2 * S.L1 ^ 3 * S.d1 * (h * S.d1) := by ring
  have h4 : 2 * S.L1 ^ 3 * S.d1 * (h * S.d1) ≤ 2 * S.L1 ^ 3 * S.d1 * (1 / S.L2 ^ 5) :=
    mul_le_mul_of_nonneg_left hhd (by positivity)
  have h5 : 2 * S.L1 ^ 3 * S.d1 * (1 / S.L2 ^ 5) ≤ S.d1 / (2 * S.L2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (4 : ℝ) * S.L2 ≤ S.L2 ^ 4 := by
      have : (4 : ℝ) ≤ S.L2 ^ 3 := by
        have : (147460 : ℝ) ^ 3 ≤ S.L2 ^ 3 := pow_le_pow_left₀ (by norm_num) hbig 3
        nlinarith [(by norm_num : (4:ℝ) ≤ 147460 ^ 3)]
      calc 4 * S.L2 ≤ S.L2 ^ 3 * S.L2 := by nlinarith
        _ = S.L2 ^ 4 := by ring
    have h7 : 4 * S.L1 ^ 3 ≤ S.L2 ^ 4 := by nlinarith
    have h8 : 2 * S.L1 ^ 3 * S.d1 * (2 * S.L2) = (4 * S.L1 ^ 3 * S.L2) * S.d1 := by ring
    rw [h8]
    have h9 : (4 * S.L1 ^ 3 * S.L2) * S.d1 ≤ (S.L2 ^ 4 * S.L2) * S.d1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hL2.le) hd.le
    have h10 : S.d1 * S.L2 ^ 5 = (S.L2 ^ 4 * S.L2) * S.d1 := by ring
    linarith
  linarith

/-- `η_b h p R² = h 𝔏₁ d₂/2 ≤ 1/(2𝔏₂³)` (the second condition of `eq:guiding-radius`). -/
theorem bnd_strength_le {h : ℝ} (_hh : 0 < h) (hf : h ≤ S.hF) :
    (1 / 2) * h * S.L1 * S.d2 ≤ 1 / (2 * S.L2 ^ 3) := by
  have hL1 : S.L1 ≤ S.L2 := S.L1_le_L2
  have hL2 := S.L2_pos
  have h1 : h * S.d2 ≤ 1 / S.L2 ^ 4 := by
    have := S.sched.retainedCal_hF_mul_d2
    have hd2 := S.d2_pos
    have : h * S.d2 ≤ S.hF * S.d2 := mul_le_mul_of_nonneg_right hf hd2.le
    exact this.trans (le_of_eq S.sched.retainedCal_hF_mul_d2)
  have hL1p : 0 < S.L1 := S.L1_pos
  have h2 : (1 / 2) * h * S.L1 * S.d2 = (1 / 2) * S.L1 * (h * S.d2) := by ring
  rw [h2]
  have h3 : (1 / 2) * S.L1 * (h * S.d2) ≤ (1 / 2) * S.L1 * (1 / S.L2 ^ 4) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  refine h3.trans ?_
  rw [show (1 / 2) * S.L1 * (1 / S.L2 ^ 4) = S.L1 / (2 * S.L2 ^ 4) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : S.L1 * S.L2 ^ 3 ≤ S.L2 * S.L2 ^ 3 := mul_le_mul_of_nonneg_right hL1 (by positivity)
  nlinarith

/-- `R_b² h/η_b ≤ C_clip²/𝔏₂⁴` (the second requirement on the clipping radius). -/
theorem bnd_clip_sq_le {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    S.bndR ^ 2 * h / (1 / 2) ≤ S.c.Cclip ^ 2 / S.L2 ^ 4 := by
  have hd2 := S.d2_pos
  have h1 : h * S.d2 ≤ 1 / S.L2 ^ 4 := by
    have : h * S.d2 ≤ S.hF * S.d2 := mul_le_mul_of_nonneg_right hf hd2.le
    exact this.trans (le_of_eq S.sched.retainedCal_hF_mul_d2)
  have h2 : S.bndR ^ 2 * h / (1 / 2) = S.c.Cclip ^ 2 * (h * S.d2) := by
    unfold bndR
    rw [mul_pow, S.bndEps_sq]
    field_simp
  rw [h2, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The radius premise: `K₀ + ε_res² + 𝔏₁ log(e d₂) ≤ (C_m + 20) d₂/𝔏₁` for `0 ≤ ε_res ≤ 4 E_b`. -/
theorem bnd_radius_le {εres : ℝ} (h0 : 0 ≤ εres) (hε : εres ≤ 4 * S.bndE) :
    S.bndK0 + εres ^ 2 + S.L1 * Real.log (Real.exp 1 * S.d2) ≤ (S.X.Cm + 20) * S.d2 / S.L1 := by
  have hd := S.d1_pos
  have hL1 : 104 ≤ S.L1 := S.L1_ge
  have hL1p : 0 < S.L1 := S.L1_pos
  have hL12 : S.L1 ≤ S.L2 := S.L1_le_L2
  have hL2 := S.L2_pos
  have hdL := S.L1_le_d1
  have hCm := S.X.Cm_ge
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  -- log term
  have hlog : Real.log (Real.exp 1 * S.d2) = 1 + Real.log S.d2 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' S.d2_pos.ne', Real.log_exp]
  have hlogd : Real.log S.d2 ≤ ((S.c.CL2 : ℝ) + 2) * S.L1 := S.sched.common.reservation_log_d2_le
  have hCL2 : (S.c.CL2 : ℝ) ≤ S.L1 / 64 := by
    have h1 := S.extra.1
    have h2 := S.CL1_le_L1
    have h3 : (1 : ℝ) ≤ S.c.CL2 := by exact_mod_cast S.c.one_le_CL2
    have h4 : (S.c.CL2 : ℝ) ≤ (S.c.CL2 : ℝ) ^ 2 := by nlinarith
    linarith
  have hL13 : S.L1 ^ 3 ≤ S.L2 := S.L1_pow_le_L2 (m := 3) (by have := S.CL2_ge_eight; omega)
  have hlogterm : S.L1 * Real.log (Real.exp 1 * S.d2) ≤ S.L2 := by
    rw [hlog]
    have h1 : 1 + Real.log S.d2 ≤ 1 + ((S.c.CL2 : ℝ) + 2) * S.L1 := by linarith
    have h2 : S.L1 * (1 + Real.log S.d2) ≤ S.L1 * (1 + ((S.c.CL2 : ℝ) + 2) * S.L1) :=
      mul_le_mul_of_nonneg_left h1 hL1p.le
    have h3 : S.L1 * (1 + ((S.c.CL2 : ℝ) + 2) * S.L1) ≤ S.L1 ^ 3 := by
      have : (S.c.CL2 : ℝ) + 2 + 1 ≤ S.L1 := by nlinarith
      nlinarith [mul_pos hL1p hL1p]
    linarith
  -- d2 / L1 ≥ L2
  have hd2L : S.L2 ≤ S.d2 / S.L1 := by
    rw [le_div_iff₀ hL1p, hd2]
    nlinarith
  have hK0 : S.bndK0 ≤ S.X.Cm * (S.d2 / S.L1) := by
    unfold bndK0
    have : S.d1 ≤ S.d2 / S.L1 := by
      rw [le_div_iff₀ hL1p, hd2]
      nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hε2 : εres ^ 2 ≤ 8 * (S.d2 / S.L1) := by
    have h1 : εres ^ 2 ≤ (4 * S.bndE) ^ 2 := pow_le_pow_left₀ h0 hε 2
    have h2 : (4 * S.bndE) ^ 2 = 16 * (S.d1 / (2 * S.L2)) := by rw [mul_pow, S.bndE_sq]; ring
    have h3 : 16 * (S.d1 / (2 * S.L2)) = 8 * (S.d1 / S.L2) := by ring
    have h4 : S.d1 / S.L2 ≤ S.d2 / S.L1 := by
      rw [div_le_div_iff₀ hL2 hL1p, hd2]
      have h5 : S.L1 ≤ S.L2 * S.L2 := by nlinarith [S.L2_ge_one]
      nlinarith [mul_le_mul_of_nonneg_left h5 hd.le]
    linarith
  have : (S.X.Cm + 20) * S.d2 / S.L1 = (S.X.Cm + 20) * (S.d2 / S.L1) := by ring
  rw [this]
  have hq : 0 ≤ S.d2 / S.L1 := by have := S.d2_pos; positivity
  nlinarith

/-- A final form of the radius premise for an absolute constant `C_G`: `C_G (C_m + 20) ≤ 𝔏₁` implies
`C_G [K₀ + ε_res² + 𝔏₁ log(e d₂)] ≤ d₂`. -/
theorem bnd_radius_const {εres CG : ℝ} (h0 : 0 ≤ εres) (hε : εres ≤ 4 * S.bndE) (hCG0 : 0 ≤ CG)
    (hCG : CG * (S.X.Cm + 20) ≤ S.L1) :
    CG * (S.bndK0 + εres ^ 2 + S.L1 * Real.log (Real.exp 1 * S.d2)) ≤ S.d2 := by
  have h := S.bnd_radius_le h0 hε
  have hL1p := S.L1_pos
  have hd2 := S.d2_pos
  have h1 : CG * (S.bndK0 + εres ^ 2 + S.L1 * Real.log (Real.exp 1 * S.d2)) ≤
      CG * ((S.X.Cm + 20) * S.d2 / S.L1) := mul_le_mul_of_nonneg_left h hCG0
  have h2 : CG * ((S.X.Cm + 20) * S.d2 / S.L1) = (CG * (S.X.Cm + 20)) * S.d2 / S.L1 := by ring
  have h3 : (CG * (S.X.Cm + 20)) * S.d2 / S.L1 ≤ S.d2 := by
    rw [div_le_iff₀ hL1p]
    nlinarith
  linarith

/-- The clipping premise: for `0 ≤ ε_res ≤ 4 E_b`, `ε_res + √(η_b h p) L ≤ 5 E_b`. -/
theorem bnd_clip_le {h εres : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) (hε : εres ≤ 4 * S.bndE) :
    εres + S.bndNoise h ≤ 5 * S.bndE := by
  have := S.bndNoise_le hh hf
  linarith

/-- For an absolute constant `C_G` with `5 C_G ≤ 𝔏₂ C_clip`: `R_b ≥ C_G [ε_res + √(η_b h p) L]`. -/
theorem bnd_clip_const {h εres CG : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) (hε : εres ≤ 4 * S.bndE)
    (hCG0 : 0 ≤ CG) (hCG : 5 * CG ≤ S.L2 * S.c.Cclip) :
    CG * (εres + S.bndNoise h) ≤ S.bndR := by
  have h1 := S.bnd_clip_le hh hf hε
  have hL2 := S.L2_pos
  have h2 : CG * (εres + S.bndNoise h) ≤ CG * (5 * S.bndE) := mul_le_mul_of_nonneg_left h1 hCG0
  have h3 : CG * (5 * S.bndE) = (5 * CG) * (S.bndEps / S.L2) := by unfold bndE; ring
  have h4 : (5 * CG) * (S.bndEps / S.L2) ≤ (S.L2 * S.c.Cclip) * (S.bndEps / S.L2) :=
    mul_le_mul_of_nonneg_right hCG (by have := S.bndEps_pos; positivity)
  have h5 : (S.L2 * S.c.Cclip) * (S.bndEps / S.L2) = S.bndR := by
    unfold bndR; field_simp
  linarith

/-- The predictor-side premises of `prop:guiding-trajectory` on a boundary interval (explicit constants). -/
structure BndGuidingFacts (h εres : ℝ) : Prop where
  K0_one_le : 1 ≤ S.bndK0
  L_one_le : 1 ≤ S.bndLcov
  radius : S.bndK0 + εres ^ 2 + S.L1 * Real.log (Real.exp 1 * S.d2) ≤ (S.X.Cm + 20) * S.d2 / S.L1
  strength : (1 / 2) * h * S.L1 * S.d2 ≤ 1 / (2 * S.L2 ^ 3)
  clip : εres + S.bndNoise h ≤ 5 * S.bndE
  noise : S.bndNoise h ≤ S.bndE
  clip_sq : S.bndR ^ 2 * h / (1 / 2) ≤ S.c.Cclip ^ 2 / S.L2 ^ 4

/-- **The boundary predictor meets the predictor-side premises of `prop:guiding-trajectory`.** -/
theorem bnd_guiding_facts {h εres : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) (h0 : 0 ≤ εres)
    (hε : εres ≤ 4 * S.bndE) : S.BndGuidingFacts h εres :=
  { K0_one_le := S.one_le_bndK0
    L_one_le := S.one_le_bndLcov
    radius := S.bnd_radius_le h0 hε
    strength := S.bnd_strength_le hh hf
    clip := S.bnd_clip_le hh hf hε
    noise := S.bndNoise_le hh hf
    clip_sq := S.bnd_clip_sq_le hh hf }

end DirApproxSchedData

end SqrtDiffusion.Parameters
