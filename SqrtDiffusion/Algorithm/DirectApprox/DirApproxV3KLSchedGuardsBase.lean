import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultExp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsFinal
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRetuneLoc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodExp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmNumerics
import SqrtDiffusion.Parameters.DirApproxV3KLSmallWitnessCal
import SqrtDiffusion.Parameters.DirApproxV3KLRetuneCoef

/-! # Scalar guards of the v3 KL assembly for a general schedule: the calibration and the schedule numerics

`docs/implementation/T5-v3-sched-guards.md`.  The committed witnesses (`DirApproxV3KLSmallWitness*`, `DirApproxV3KLEulerMultWitness`, `DirApproxV3KLDomWireClsWitness`) discharge the scalar
hypotheses of the v3 KL assembly only at one calibrated schedule `S2` (Dirac prior, `h = h_c`).  This module and its successors (`DirApproxV3KLSchedGuards*`) prove them for **every**
`S : DirApproxSchedData` and every coarse step size `h_f ≤ h ≤ h_c`.

This file contains

* `DirKLSchedCal S`: the extra conditions on the *early* absolute constants (chosen before `C_0`, `C_{𝔏₂}`, `C_{𝔏₁}` in the order-of-choice paragraph of `app:parameters`): the
  lower bounds `DirApproxCompBounds S.A` (`C_L ≥ 1`, `K_est ≥ 1`, `C_res ≥ 2 C_est`, `C_poly`), `DirApproxCompExtra S.c` and `κ_mix ≥ 1/4 + c_rep + 8/𝔏₁` (`c_rep = dirKLRepConst`).  (`DirKLSchedCalLast`: `c_m = 1/32`, `C_m = 16`, only for the
  last coarse scale.)  The committed schedule `S2` satisfies both (see `DirApproxV3KLSchedGuardsWitness`).
* the schedule numerics on `[h_f, h_c]` that the guards use: powers of `𝔏₂`, `J ≤ 2 𝔏₁²`, `h t_h = 𝔏₂⁻⁴`, `t_h ≥ 𝔏₂³`, `d₂ (h ε_n)² ≤ 𝔏₁² 𝔏₂⁻¹³`, `a_h 𝔏₁ 𝔡₂ ≤ 1/8`, ...
* the node budget `Knode S h` and its bounds (`Knode_le`: `≤ 1000 J³ d₁ 𝔏₂²`).
-/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

/-- **The replica tolerance constant** `c_rep` of the literal exception event (manuscript l.1058-1085, `lem:kl-test`): each KL replica differs by at most `c_rep/𝔏₂` from the same replica
with exact means.  It is a small ABSOLUTE constant, fixed together with the `κ`-factors (before `C_0`, `C_{𝔏₂}`, `C_{𝔏₁}`); the forward KL schedule `klSched` has median tolerance `η = c_rep/𝔏₂`. -/
def dirKLRepConst : ℝ := 1 / 64

theorem dirKLRepConst_pos : 0 < dirKLRepConst := by unfold dirKLRepConst; norm_num

theorem dirKLRepConst_le : dirKLRepConst ≤ 1 / 16 := by unfold dirKLRepConst; norm_num

/-- **The extra calibration of the early absolute constants** used by the scalar guards of the v3 KL assembly (`app:parameters`, *Order of constants*: `κ`, the soundness and completeness
constants, `C_est`, `K_est`, `C_L` are fixed before `C_0`, `C_{𝔏₂}`, `C_{𝔏₁}`):

* `compBounds : DirApproxCompBounds S.A`: `C_L ≥ 1`, `K_est ≥ 1` (the nodal estimate-error allowance `ε_n = K_est E_h` dominates the cache error `E_c ≤ E_h`), `C_res ≥ 2 C_est`, `2^{C_poly - 1} ≥` the
  absolute prefactor of the exact residual;
* `compExtra : DirApproxCompExtra S.c`: `32 √c_2 ≤ C_{𝔏₁}` for the interpolation remainder constant `c_2`;
* `κmix_lower : 1/4 + c_rep + 8/𝔏₁ ≤ κ_mix`: the critical factor of the mixed-time Jeffreys test is not tiny (`κ_mix ∈ (0, 2]` in `DirApproxConsts`; `κ_mix ≤ 1` is allowed).  For a fixed constant `κ_mix` this is a lower bound on `C_{𝔏₁}` (`𝔏₁ ≥ 10⁵⁴`, so any absolute `κ_mix ≥ 1/4 + c_rep + 10⁻⁵³` satisfies it).

These are conditions on constants chosen *first*; they do not involve `C_{𝔏₁}`, `C_{𝔏₂}`, `n₀`, `d⋆`.  No other condition beyond `DirApproxSchedData` is used by the scalar guards. -/
structure DirKLSchedCal (S : DirApproxSchedData) : Prop where
  compBounds : DirApproxCompBounds S.A
  compExtra : DirApproxCompExtra S.c
  κmix_lower : 1 / 4 + dirKLRepConst + 8 / S.L1 ≤ S.X.κmix

/-- The moment constants of the fine step: needed only for the last coarse scale (`lem:last-coarse-acceptance`; the starting event `(1/32, 16 d₁)`). -/
structure DirKLSchedCalLast (S : DirApproxSchedData) : Prop where
  cm_eq : S.X.cm = 1 / 32
  Cm_eq : S.X.Cm = 16

section Base

variable (S : DirApproxSchedData)

/-! ### Powers of `𝔏₁`, `𝔏₂`, and the node count `J` (no step size) -/

theorem pow_ge_self (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : 1 ≤ k) : M ≤ M ^ k := by
  calc M = M ^ 1 := (pow_one M).symm
    _ ≤ M ^ k := pow_le_pow_right₀ hM hk

theorem L2_huge : (10 : ℝ) ^ 100 ≤ S.L2 := by
  have h1 : (10 : ℝ) ^ 54 ≤ S.L1 := S.ten_pow_54_le_L1
  have h2 := S.L1_pow_eight_le_L2
  have h3 : ((10 : ℝ) ^ 54) ^ 8 ≤ S.L1 ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
  have h4 : (10 : ℝ) ^ 100 ≤ ((10 : ℝ) ^ 54) ^ 8 := by norm_num
  linarith

theorem hM_big : 1.2e12 * S.L1 ^ 2 ≤ S.L2 := by
  have h8 := S.L1_pow_eight_le_L2
  have hx := S.L1_ge
  have h6 : (104:ℝ) ^ 6 ≤ S.L1 ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
  have : S.L1 ^ 8 = S.L1 ^ 6 * S.L1 ^ 2 := by ring
  nlinarith [sq_nonneg S.L1]

theorem hM16 : 1e16 ≤ S.L2 := by
  have h1 := hM_big S
  have hx := S.L1_ge
  nlinarith

theorem J_ge : S.L1 ≤ (S.J : ℝ) := by
  have h2 : (S.J : ℝ) ≥ S.c.C0 * S.L1 := (S.sched.common.J_bounds).1
  have h3 := S.c.one_le_C0
  have h4 := S.L1_pos
  nlinarith

theorem J_le2 : (S.J : ℝ) ≤ 2 * S.L1 ^ 2 := by
  have h1 := S.J_le
  have h2 := S.C0_sq_le
  have hx := S.L1_ge
  have h3 := S.c.one_le_C0
  have hC : S.c.C0 ≤ S.L1 := by nlinarith
  nlinarith

theorem one_le_J : (1 : ℝ) ≤ S.J := by
  have := J_ge S; have := S.L1_ge; linarith

theorem J4_le : (S.J : ℝ) ^ 4 ≤ 16 * S.L2 := by
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2 S
  have h4 : (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := pow_le_pow_left₀ hJ0 hJ2 4
  calc (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := h4
    _ = 16 * S.L1 ^ 8 := by ring
    _ ≤ 16 * S.L2 := by linarith

theorem Cs_le : S.X.Cstar ≤ S.L1 :=
  S.K_le_L1 (K := S.X.Cstar) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.2.2.2.2.2.1
    nlinarith [(dirApproxM_ge S.X).1]))

theorem hκp_le : 4225 * S.X.κp ≤ S.L1 :=
  S.K_le_L1 (K := 4225 * S.X.κp) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.1
    nlinarith [(dirApproxM_ge S.X).1]))

/-- `1/κ ≤ 𝔏₁` (the factor `κ` of the tests is at least `1/𝔏₁`). -/
theorem inv_kappa_le : 1 / S.X.κ ≤ S.L1 :=
  S.K_le_L1 (K := 1 / S.X.κ) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.2.2.1
    nlinarith [(dirApproxM_ge S.X).1]))

theorem Kest_le_L1 : S.A.Kest ≤ S.L1 := S.bounds.Kest_le.trans S.Kl_le_L1

theorem one_le_d1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le

theorem L1_le_d1 : S.L1 ≤ S.d1 := by
  have h := S.sched.retainedCal_n0_add_L1_le_d1
  have hn := S.sched.n0_pos
  linarith

theorem d1_huge : (10 : ℝ) ^ 54 ≤ S.d1 := (S.ten_pow_54_le_L1).trans (L1_le_d1 S)

theorem L1_pow48 : S.L1 ^ 48 ≤ S.L2 ^ 6 := by
  calc S.L1 ^ 48 = (S.L1 ^ 8) ^ 6 := by ring
    _ ≤ S.L2 ^ 6 := pow_le_pow_left₀ (by have := S.L1_pos; positivity) S.L1_pow_eight_le_L2 6

theorem L1_pow6_le : S.L1 ^ 6 ≤ S.L2 := by
  have : S.L1 ^ 6 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith [S.L1_ge]) (by norm_num)
  linarith [S.L1_pow_eight_le_L2]

/-! ### The interpolation remainder constant, `A`, and the trajectory scale (these need `DirApproxCompExtra`) -/

/-- `c₂ = interpolationRemainderConstant 2`. -/
abbrev c2 : ℝ := Posterior.interpolationRemainderConstant 2

theorem c2_pos : 0 < c2 := by
  have := interpolationRemainderConstant_two_ge_134
  show 0 < Posterior.interpolationRemainderConstant 2
  linarith

variable {S}

theorem c2_le (G : DirKLSchedCal S) : c2 ≤ S.L1 ^ 2 / 1024 := by
  have h1 : 32 * Real.sqrt c2 ≤ S.c.CL1 := G.compExtra
  have h2 : S.c.CL1 ≤ S.L1 := S.CL1_le_L1
  have hs : 0 ≤ Real.sqrt c2 := Real.sqrt_nonneg _
  have hsq : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt c2_pos.le
  have : 32 * Real.sqrt c2 ≤ S.L1 := h1.trans h2
  nlinarith

theorem A_le (G : DirKLSchedCal S) : coarseTrajectoryA ≤ 600 * S.L1 := by
  have h1 : 32 * Real.sqrt c2 ≤ S.c.CL1 := G.compExtra
  have h2 : S.c.CL1 ≤ S.L1 := S.CL1_le_L1
  have hs : 0 ≤ Real.sqrt c2 := Real.sqrt_nonneg _
  have h6 : Real.sqrt (6 * c2) ≤ 2.45 * Real.sqrt c2 := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 6 ≤ 2.45 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this hs
  unfold coarseTrajectoryA
  have : 6912 * Real.sqrt (6 * c2) ≤ 6912 * (2.45 * Real.sqrt c2) :=
    mul_le_mul_of_nonneg_left h6 (by norm_num)
  nlinarith

theorem c2J (G : DirKLSchedCal S) : c2 * (S.J : ℝ) ^ 3 ≤ S.L2 / 128 := by
  have h1 := c2_le G
  have h2 := J_le2 S
  have h8 := S.L1_pow_eight_le_L2
  have hx := S.L1_ge
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 h2 3
  have hc20 := c2_pos
  calc c2 * (S.J : ℝ) ^ 3 ≤ (S.L1 ^ 2 / 1024) * (2 * S.L1 ^ 2) ^ 3 := by
        apply mul_le_mul h1 hJ3 (by positivity) (by positivity)
    _ = S.L1 ^ 8 / 128 := by ring
    _ ≤ S.L2 / 128 := by linarith

theorem AhJ (G : DirKLSchedCal S) : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ S.L2 ^ 6 := by
  have h1 := A_le G
  have h2 := Cs_le S
  have h3 := J_le2 S
  have hx := S.L1_ge
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hA0 : 0 ≤ coarseTrajectoryA := by unfold coarseTrajectoryA; positivity
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have hJ4 : (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := pow_le_pow_left₀ hJ0 h3 4
  have h38 : (104:ℝ) ^ 38 ≤ S.L1 ^ 38 := pow_le_pow_left₀ (by norm_num) hx 38
  have h48 := L1_pow48 S
  calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ (600 * S.L1) * S.L1 * (2 * S.L1 ^ 2) ^ 4 := by
        apply mul_le_mul (mul_le_mul h1 h2 hC0 (by positivity)) hJ4 (by positivity) (by positivity)
    _ = 9600 * S.L1 ^ 10 := by ring
    _ ≤ S.L1 ^ 38 * S.L1 ^ 10 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (9600:ℝ) ≤ 104 ^ 38 := by norm_num
        linarith
    _ = S.L1 ^ 48 := by ring
    _ ≤ S.L2 ^ 6 := h48

variable (S)

/-! ### Three elementary bounds for the trajectory scale (`y = h`, `T = t_h`, `M = 𝔏₂`) -/

theorem yu_bound (M y T Q c2' J : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (hQ : Q = 16 * J ^ 3 / M) (hc2J : c2' * J ^ 3 ≤ M / 128) (hc2 : 0 ≤ c2') (hJ : 0 ≤ J) (hT : 0 < T) :
    y * Real.sqrt (128 * c2' * Q * (12 * T)) ≤ 1 / 100 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hR0 : 0 ≤ 128 * c2' * Q * (12 * T) := by positivity
  have hsq : (y * Real.sqrt (128 * c2' * Q * (12 * T))) ^ 2 = y ^ 2 * (128 * c2' * Q * (12 * T)) := by
    rw [mul_pow, Real.sq_sqrt hR0]
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have hc : y ^ 2 * (128 * c2' * Q * (12 * T)) = 24576 * (c2' * J ^ 3) * (T * y ^ 2) / M := by
    rw [hQ]; field_simp; ring
  have hM11 : M ≤ M ^ 11 := pow_ge_self M hM1 11 (by norm_num)
  have hfin : y ^ 2 * (128 * c2' * Q * (12 * T)) ≤ 1 / 10000 := by
    rw [hc]
    have h1 : 24576 * (c2' * J ^ 3) * (T * y ^ 2) ≤ 24576 * (M / 128) * (1 / M ^ 11) := by
      have hTy0 : 0 ≤ T * y ^ 2 := by positivity
      have : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
      have hcj0 : 0 ≤ c2' * J ^ 3 := by positivity
      calc 24576 * (c2' * J ^ 3) * (T * y ^ 2) ≤ 24576 * (M / 128) * (T * y ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hTy0
            linarith
        _ ≤ 24576 * (M / 128) * (1 / M ^ 11) := by
            apply mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 24576 * (M / 128) * (1 / M ^ 11) / M = 192 / M ^ 11 := by field_simp; ring
    have h3 : 192 / M ^ 11 ≤ 192 / M := by
      apply div_le_div_of_nonneg_left (by norm_num) hM0 hM11
    have h4 : 192 / M ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
    calc 24576 * (c2' * J ^ 3) * (T * y ^ 2) / M ≤ 24576 * (M / 128) * (1 / M ^ 11) / M :=
          div_le_div_of_nonneg_right h1 hM0.le
      _ ≤ 1 / 10000 := by rw [h2]; linarith
  have hyu0 : 0 ≤ y * Real.sqrt (128 * c2' * Q * (12 * T)) := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hsq]; nlinarith

theorem ey_bound (M y T e : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (he0 : 0 ≤ e) (he2 : e ^ 2 ≤ T / M) (hT : 0 < T) : y * e ≤ 1 / 100 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have hM11 : M ≤ M ^ 11 := pow_ge_self M hM1 11 (by norm_num)
  have h1 : (y * e) ^ 2 ≤ y ^ 2 * (T / M) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left he2 (by positivity)
  have h2 : y ^ 2 * (T / M) = (T * y ^ 2) / M := by ring
  have h3 : (T * y ^ 2) / M ≤ 1 / 10000 := by
    have : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
    have h4 : 1 / M ^ 11 ≤ 1 / M := one_div_le_one_div_of_le hM0 hM11
    have h5 : 1 / M ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
    calc (T * y ^ 2) / M ≤ T * y ^ 2 := div_le_self (by positivity) hM1
      _ ≤ 1 / M ^ 11 := this
      _ ≤ 1 / M := h4
      _ ≤ 1 / 10000 := h5
  have hye0 : 0 ≤ y * e := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  nlinarith

theorem delta_bound (M y T Ah : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (hAh0 : 0 ≤ Ah) (hAh : Ah ≤ M ^ 6) (hT : 0 < T) : (Ah * y) ^ 2 * (T / M) ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have h1 : (Ah * y) ^ 2 * (T / M) = Ah ^ 2 * (T * y ^ 2) / M := by ring
  have h2 : Ah ^ 2 ≤ M ^ 12 := by
    calc Ah ^ 2 ≤ (M ^ 6) ^ 2 := pow_le_pow_left₀ hAh0 hAh 2
      _ = M ^ 12 := by ring
  have h3 : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
  rw [h1]
  have hTy0 : 0 ≤ T * y ^ 2 := by positivity
  calc Ah ^ 2 * (T * y ^ 2) / M ≤ M ^ 12 * (1 / M ^ 11) / M := by
        apply div_le_div_of_nonneg_right _ hM0.le
        exact mul_le_mul h2 h3 hTy0 (by positivity)
    _ = 1 := by field_simp


/-! ### The step size window `h_f ≤ h ≤ h_c` -/

section Window

variable {S} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include hlo hhi

theorem h_pos : 0 < h := S.sched.hF_pos.trans_le hlo

theorem h_mul_tol : h * S.tol h = 1 / S.L2 ^ 4 := S.step_mul_tol hlo

theorem h_le_inv : h ≤ 1 / S.L2 ^ 7 := S.step_le_inv_L2_pow_seven hhi

theorem h_small : 12 * h ≤ 1 / 4 := by
  have hh := h_pos hlo hhi
  have h1 := h_le_inv hlo hhi
  have hL := L2_huge S
  have : 1 / S.L2 ^ 7 ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
    have : (100:ℝ) ≤ 10 ^ 100 := by norm_num
    linarith
  linarith

theorem tol_ge : S.L2 ^ 3 ≤ S.tol h := by
  have hh := h_pos hlo hhi
  have e := h_mul_tol hlo hhi
  have h1 := h_le_inv hlo hhi
  have hL := S.L2_pos
  have ht := S.tol_pos h
  -- tol = 1/(L2^4 h) ≥ L2^7/L2^4
  have : S.L2 ^ 7 * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ S.L2 ^ 7)
    have e2 : S.L2 ^ 7 * (1 / S.L2 ^ 7) = 1 := by field_simp
    linarith
  by_contra hcon
  push Not at hcon
  have h3 : S.tol h * h < S.L2 ^ 3 * h := mul_lt_mul_of_pos_right hcon hh
  have h4 : S.L2 ^ 4 * (S.tol h * h) = 1 := by
    have : S.L2 ^ 4 * (h * S.tol h) = 1 := by rw [e]; field_simp
    linarith [mul_comm h (S.tol h)]
  have h5 : S.L2 ^ 4 * (S.L2 ^ 3 * h) ≤ 1 := by nlinarith
  have h6 : S.L2 ^ 4 * (S.tol h * h) < S.L2 ^ 4 * (S.L2 ^ 3 * h) :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  linarith

theorem tol_ge_one : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi

theorem tol_le_d2 : S.tol h ≤ S.d2 := S.sched.retainedCal_tolerance_le_d2 h

theorem tol_div_L2_le_d1 : S.tol h / S.L2 ≤ S.d1 := by
  have hL := S.L2_pos
  have htol := tol_le_d2 hlo hhi
  rw [div_le_iff₀ hL]
  have : S.tol h ≤ S.d2 := htol
  rw [S.d2_eq] at this
  linarith

/-- `𝔡₂ (h ε_n)² ≤ 𝔏₁² / 𝔏₂¹³`, from `𝔡₂ (h E_h)² ≤ 𝔏₂⁻¹³` and `K_est ≤ 𝔏₁`. -/
theorem U_sq_d2 : S.d2 * (h * S.epsN h) ^ 2 ≤ S.L1 ^ 2 / S.L2 ^ 13 := by
  have hh := h_pos hlo hhi
  have h1 := S.sched.retainedCal_d2_mul_hE_sq_le hh.le hhi
  have hK := Kest_le_L1 S
  have hK0 := S.A.Kest_nonneg
  have hL2 := S.L2_pos
  have e : (h * S.epsN h) ^ 2 = S.A.Kest ^ 2 * (h * S.E h) ^ 2 := by
    unfold DirApproxSchedData.epsN; ring
  rw [e]
  have h2 : S.A.Kest ^ 2 ≤ S.L1 ^ 2 := pow_le_pow_left₀ hK0 hK 2
  have h3 : S.d2 * (h * S.E h) ^ 2 ≤ 1 / S.L2 ^ 13 := h1
  calc S.d2 * (S.A.Kest ^ 2 * (h * S.E h) ^ 2) = S.A.Kest ^ 2 * (S.d2 * (h * S.E h) ^ 2) := by ring
    _ ≤ S.L1 ^ 2 * (1 / S.L2 ^ 13) := by
        apply mul_le_mul h2 h3 (by have := S.d2_pos; positivity) (by positivity)
    _ = S.L1 ^ 2 / S.L2 ^ 13 := by ring

/-- `d₁ (h ε_n)² ≤ 𝔏₂⁻¹³`. -/
theorem U_sq_d1 : S.d1 * (h * S.epsN h) ^ 2 ≤ 1 / S.L2 ^ 13 := by
  have h1 := U_sq_d2 hlo hhi
  have hL := S.L2_pos
  have hsq := S.L1_sq_le_L2
  have e : S.d2 = S.L2 * S.d1 := rfl
  rw [e] at h1
  have h2 : S.L2 * (S.d1 * (h * S.epsN h) ^ 2) ≤ S.L2 / S.L2 ^ 13 := by
    calc S.L2 * (S.d1 * (h * S.epsN h) ^ 2) = S.L2 * S.d1 * (h * S.epsN h) ^ 2 := by ring
      _ ≤ S.L1 ^ 2 / S.L2 ^ 13 := h1
      _ ≤ S.L2 / S.L2 ^ 13 := div_le_div_of_nonneg_right hsq (by positivity)
  have h3 : S.L2 / S.L2 ^ 13 = S.L2 * (1 / S.L2 ^ 13) := by ring
  rw [h3] at h2
  exact le_of_mul_le_mul_left h2 hL

theorem U_sq_le : (h * S.epsN h) ^ 2 ≤ 1 / S.L2 ^ 13 := by
  have h1 := U_sq_d1 hlo hhi
  have hd1 := one_le_d1 S
  have hU0 : 0 ≤ (h * S.epsN h) ^ 2 := sq_nonneg _
  nlinarith

theorem U_nonneg : 0 ≤ h * S.epsN h := by
  have := h_pos hlo hhi; have := S.epsN_nonneg h; positivity

theorem U_le : h * S.epsN h ≤ 1 / S.L2 ^ 6 := by
  have h1 := U_sq_le hlo hhi
  have hL := S.L2_pos
  have hL1 : 1 ≤ S.L2 := by linarith [L2_huge S]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow, show ((S.L2 ^ 6) ^ 2) = S.L2 ^ 12 by ring]
  refine h1.trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  have : S.L2 ^ 12 ≤ S.L2 ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
  exact this

theorem epsN_sq : S.epsN h ^ 2 ≤ S.tol h / S.L2 := by
  have hh := S.epsN_le (h := h)
  have h0 : 0 ≤ S.epsN h := S.epsN_nonneg h
  have : 0 ≤ S.tol h / S.L2 := by have := S.tol_pos h; have := S.L2_pos; positivity
  calc S.epsN h ^ 2 ≤ Real.sqrt (S.tol h / S.L2) ^ 2 := pow_le_pow_left₀ h0 hh 2
    _ = _ := Real.sq_sqrt this

theorem aL1d2_le : S.prec h * S.L1 * S.d2 ≤ 1 / 8 := by
  have hY := S.Y_le (h := h) hhi (K := 12) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have hθ : S.A.θ ≤ 1 / 64 := S.theta_le_max.trans S.thetaMax_le_sixtyfourth
  have hL2 := S.L2_pos
  have h1 : S.A.θ / S.L2 ≤ (1 / 64) / S.L2 := div_le_div_of_nonneg_right hθ hL2.le
  have h2 : 12 * (S.prec h * S.L1 ^ 2 * S.d2) ≤ (1 / 64) / S.L2 := hY.trans h1
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hL1 := S.one_lt_L1
  have h3 : S.prec h * S.L1 * S.d2 ≤ S.prec h * S.L1 ^ 2 * S.d2 := by
    have : S.prec h * S.L1 * S.d2 * 1 ≤ S.prec h * S.L1 * S.d2 * S.L1 :=
      mul_le_mul_of_nonneg_left hL1.le (by positivity)
    nlinarith
  have hL2h := L2_huge S
  have : (1 / 64 : ℝ) / S.L2 ≤ 1 / 64 := by
    rw [div_le_iff₀ hL2]; nlinarith
  linarith

theorem aY_le : S.prec h * S.L1 ^ 2 * S.d2 ≤ 1 / (768 * S.L2) := by
  have hY := S.Y_le (h := h) hhi (K := 12) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have hθ : S.A.θ ≤ 1 / 64 := S.theta_le_max.trans S.thetaMax_le_sixtyfourth
  have hL2 := S.L2_pos
  have h1 : S.A.θ / S.L2 ≤ (1 / 64) / S.L2 := div_le_div_of_nonneg_right hθ hL2.le
  have h2 : 12 * (S.prec h * S.L1 ^ 2 * S.d2) ≤ (1 / 64) / S.L2 := hY.trans h1
  have e : (1 / 64 : ℝ) / S.L2 = 12 * (1 / (768 * S.L2)) := by field_simp; norm_num
  rw [e] at h2
  linarith

theorem prec_d1_small : S.prec h * S.d1 ≤ 1 / S.L2 ^ 6 := by
  have hap := S.prec_pos h
  have hd1 := S.d1_pos
  have hL := S.L2_pos
  have haD := S.prec_le_inv_L2_pow_five hhi
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have e : S.prec h * S.d2 = (S.prec h * S.d1) * S.L2 := by rw [hd2]; ring
  rw [e] at haD
  have h6 : (S.prec h * S.d1) * S.L2 ≤ (1 / S.L2 ^ 6) * S.L2 := by
    refine haD.trans (le_of_eq ?_)
    field_simp
  exact le_of_mul_le_mul_right h6 hL

/-- `(h E_h)² = a_h / 𝔏₂⁶` on `h_f ≤ h ≤ h_c` (`a_h = c_a η h`, `h L_h = 𝔏₂⁻⁴`, `E_h² = c_a η L_h/𝔏₂²`). -/
theorem hE_sq : (h * S.E h) ^ 2 = S.prec h / S.L2 ^ 6 := by
  have hE : S.E h ^ 2 = S.c.ca * S.sched.eta * S.tol h / S.L2 ^ 2 := S.sched.retainedCal_E_sq h
  have e : h * S.tol h = 1 / S.L2 ^ 4 := h_mul_tol hlo hhi
  have hp : S.prec h = S.c.ca * S.sched.eta * h := by
    show S.sched.precision h = _
    unfold ReferenceSchedule.precision
    rw [S.barH_eq_of_hF_le hlo]
    rfl
  have hL := S.L2_pos
  rw [mul_pow, hE, hp]
  have : h ^ 2 * (S.c.ca * S.sched.eta * S.tol h / S.L2 ^ 2) =
      S.c.ca * S.sched.eta * h * (h * S.tol h) / S.L2 ^ 2 := by ring
  rw [this, e]
  field_simp

/-- `(h ε_n)² ≤ 𝔏₁² a_h / 𝔏₂⁶`. -/
theorem U_sq_a : (h * S.epsN h) ^ 2 ≤ S.L1 ^ 2 * S.prec h / S.L2 ^ 6 := by
  have hK := Kest_le_L1 S
  have hK0 := S.A.Kest_nonneg
  have e : (h * S.epsN h) ^ 2 = S.A.Kest ^ 2 * (h * S.E h) ^ 2 := by
    unfold DirApproxSchedData.epsN; ring
  rw [e, hE_sq hlo hhi]
  have h2 : S.A.Kest ^ 2 ≤ S.L1 ^ 2 := pow_le_pow_left₀ hK0 hK 2
  have ha := S.prec_pos h
  have hL := S.L2_pos
  calc S.A.Kest ^ 2 * (S.prec h / S.L2 ^ 6) ≤ S.L1 ^ 2 * (S.prec h / S.L2 ^ 6) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = S.L1 ^ 2 * S.prec h / S.L2 ^ 6 := by ring

theorem Ec_le_epsN' (G : DirKLSchedCal S) : S.Ec h ≤ S.epsN h := S.Ec_le_epsN G.compBounds.Kest_ge hhi

theorem Ec_sq_le_d1 : S.Ec h ^ 2 ≤ S.d1 := by
  have h0 := S.Ec_nonneg h
  have h1 := S.Ec_le hhi
  have hL2p := S.L2_pos
  have hL2 := L2_huge S
  have h2 := tol_div_L2_le_d1 hlo hhi
  have h3 : S.Ec h ^ 2 ≤ (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 = S.tol h / S.L2 / S.L2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by have := S.tol_pos h; positivity)]
  have h5 : S.tol h / S.L2 / S.L2 ^ 2 ≤ S.tol h / S.L2 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 1 ≤ S.L2 ^ 2 := by nlinarith
    have h6 : 0 ≤ S.tol h / S.L2 := by have := S.tol_pos h; positivity
    nlinarith [mul_le_mul_of_nonneg_left this h6, div_mul_cancel₀ (S.tol h) hL2p.ne']
  linarith

theorem Ec_sq_le_tol : S.Ec h ^ 2 ≤ S.tol h / S.L2 ^ 3 := by
  have h0 := S.Ec_nonneg h
  have h1 := S.Ec_le hhi
  have hL := S.L2_pos
  have ht := S.tol_pos h
  have h3 : S.Ec h ^ 2 ≤ (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 = S.tol h / S.L2 ^ 3 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  linarith

end Window

end Base

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
