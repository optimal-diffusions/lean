import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The scalar data of the sampler for KL accuracy
(`top_down_proof.tex`, `thm:kl`, `alg:kl-sampler`)

`docs/implementation/V3-kl.md`.

`KLScales` collects the real parameters of Theorem `thm:kl` and Algorithm `alg:kl-sampler` with the
elementary facts about them that the proof of `thm:kl` uses:

* `ξ ∈ (0, 1/4)`, `1 ≤ d⋆`, `√d⋆ ≤ n₀ ≤ d⋆`, `𝔏₀ ≥ 1`, `log d⋆ ≤ 𝔏₀`, `-log ξ ≤ 𝔏₀`
  (all follow from the definition `𝔏₀ = log(d/(√δ ξ))`, `d⋆ ≤ d`; see `V3KLParameters`);
* `L_u ≤ C_u 𝔏₀` (`L_u = u_max - u_min`; `Parameters.Common.reservation_window_le_linear`);
* `0 ≤ ε_sc ≤ ε̄`, `B = C_B √(d⋆/n₀) 𝔏₀^𝗯` with `C_B ≥ 1`, `𝗯 ≥ 1`, `C_H ≥ 1`, `C_M > 0`
  and the smallness assumption `C_H (ξ² + B² ε̄²) ≤ 1/4` of `thm:kl`;
* Claim `claim:count`: `W₀ < W`, `V₀ > 0`, `W₀ ≤ n₀ Λ`, `√V₀ ≤ n₀ Λ` for a logarithmic factor
  `Λ ≥ 1` (`Λ = 𝔏₂^C`), and the full allowance `W ≤ C_W d⋆ Λ`.

The derived quantities are those of `alg:kl-sampler`: `ϖ = ξ² + B²ε̄²`, `ε_H = C_H ϖ`,
`θ_r = ε_H n₀/d⋆`, `M_ϖ = min {W, ⌈W₀ + C_M √(V₀/ϖ)⌉}`.
-/

noncomputable section

namespace SqrtDiffusion.Algorithm.V3KL

structure KLScales where
  dstar : ℝ
  n0 : ℝ
  xi : ℝ
  epsbar : ℝ
  epsSc : ℝ
  L0 : ℝ
  Lu : ℝ
  W0 : ℝ
  V0 : ℝ
  Lam : ℝ
  W : ℕ
  b : ℕ
  CB : ℝ
  CH : ℝ
  CM : ℝ
  Cu : ℝ
  CW : ℝ
  xi_pos : 0 < xi
  xi_lt : xi < 1 / 4
  one_le_dstar : 1 ≤ dstar
  sqrt_dstar_le : Real.sqrt dstar ≤ n0
  n0_le_dstar : n0 ≤ dstar
  one_le_L0 : 1 ≤ L0
  log_dstar_le : Real.log dstar ≤ L0
  neg_log_xi_le : -Real.log xi ≤ L0
  Lu_nonneg : 0 ≤ Lu
  Lu_le : Lu ≤ Cu * L0
  Cu_nonneg : 0 ≤ Cu
  epsSc_nonneg : 0 ≤ epsSc
  epsSc_le : epsSc ≤ epsbar
  one_le_CB : 1 ≤ CB
  one_le_b : 1 ≤ b
  one_le_CH : 1 ≤ CH
  CM_pos : 0 < CM
  one_le_W : 1 ≤ W
  W0_nonneg : 0 ≤ W0
  W0_lt_W : W0 < W
  V0_pos : 0 < V0
  one_le_Lam : 1 ≤ Lam
  W0_le : W0 ≤ n0 * Lam
  sqrt_V0_le : Real.sqrt V0 ≤ n0 * Lam
  W_le : (W : ℝ) ≤ CW * dstar * Lam
  CW_nonneg : 0 ≤ CW
  /-- The smallness assumption of `thm:kl`: `C_H (ξ² + B² ε̄²) ≤ 1/4`. -/
  small : CH * (xi ^ 2 + (CB * Real.sqrt (dstar / n0) * L0 ^ b) ^ 2 * epsbar ^ 2) ≤ 1 / 4

namespace KLScales

variable (sc : KLScales)

/-- The score coefficient `B = C_B √(d⋆/n₀) 𝔏₀^𝗯`. -/
def B : ℝ := sc.CB * Real.sqrt (sc.dstar / sc.n0) * sc.L0 ^ sc.b

/-- `ϖ = ξ² + B² ε̄²`. -/
def varpi : ℝ := sc.xi ^ 2 + sc.B ^ 2 * sc.epsbar ^ 2

/-- `ε_H = C_H ϖ`. -/
def epsH : ℝ := sc.CH * sc.varpi

/-- The success probability `θ_r = ε_H n₀/d⋆` of the coin. -/
def theta : ℝ := sc.epsH * sc.n0 / sc.dstar

/-- The prescribed cap `M_ϖ = min {W, ⌈W₀ + C_M √(V₀/ϖ)⌉}`. -/
def Mvarpi : ℕ := min sc.W ⌈sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi)⌉₊

theorem n0_pos : 0 < sc.n0 :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith [sc.one_le_dstar])) sc.sqrt_dstar_le

theorem one_le_n0 : 1 ≤ sc.n0 := by
  have := Real.one_le_sqrt.2 sc.one_le_dstar
  linarith [sc.sqrt_dstar_le]

theorem dstar_pos : 0 < sc.dstar := by linarith [sc.one_le_dstar]

theorem one_le_dstar_div : 1 ≤ sc.dstar / sc.n0 := by
  rw [le_div_iff₀ sc.n0_pos]; linarith [sc.n0_le_dstar]

theorem B_sq : sc.B ^ 2 = sc.CB ^ 2 * (sc.dstar / sc.n0) * sc.L0 ^ (2 * sc.b) := by
  unfold B
  have : (sc.CB * Real.sqrt (sc.dstar / sc.n0) * sc.L0 ^ sc.b) ^ 2 =
      sc.CB ^ 2 * (Real.sqrt (sc.dstar / sc.n0)) ^ 2 * (sc.L0 ^ sc.b) ^ 2 := by ring
  rw [this, Real.sq_sqrt (by have := sc.one_le_dstar_div; linarith), ← pow_mul, mul_comm sc.b 2]

theorem B_nonneg : 0 ≤ sc.B := by
  unfold B
  have := sc.n0_pos
  have := sc.one_le_CB
  have := sc.one_le_L0
  positivity

/-- `L₀ ≤ B²`. -/
theorem L0_le_B_sq : sc.L0 ≤ sc.B ^ 2 := by
  rw [sc.B_sq]
  have h1 := sc.one_le_CB
  have h2 := sc.one_le_dstar_div
  have h3 := sc.one_le_L0
  have h4 : sc.L0 ≤ sc.L0 ^ (2 * sc.b) := by
    calc sc.L0 = sc.L0 ^ 1 := (pow_one _).symm
      _ ≤ sc.L0 ^ (2 * sc.b) := pow_le_pow_right₀ h3 (by have := sc.one_le_b; omega)
  have h5 : 1 ≤ sc.CB ^ 2 * (sc.dstar / sc.n0) := by nlinarith
  have h6 : 0 ≤ sc.L0 ^ (2 * sc.b) := by positivity
  nlinarith

theorem varpi_eq : sc.varpi = sc.xi ^ 2 + sc.B ^ 2 * sc.epsbar ^ 2 := rfl

theorem small' : sc.CH * sc.varpi ≤ 1 / 4 := sc.small

theorem xi_sq_le_varpi : sc.xi ^ 2 ≤ sc.varpi := by
  unfold varpi; nlinarith [sq_nonneg (sc.B * sc.epsbar), sq_nonneg sc.B, sq_nonneg sc.epsbar,
    mul_nonneg (sq_nonneg sc.B) (sq_nonneg sc.epsbar)]

theorem varpi_pos : 0 < sc.varpi :=
  lt_of_lt_of_le (pow_pos sc.xi_pos 2) sc.xi_sq_le_varpi

theorem varpi_le : sc.varpi ≤ 1 / 4 := by
  have := sc.small'
  have := sc.varpi_pos
  have := sc.one_le_CH
  nlinarith

theorem epsH_pos : 0 < sc.epsH := mul_pos (by linarith [sc.one_le_CH]) sc.varpi_pos

theorem epsH_le : sc.epsH ≤ 1 / 4 := sc.small'

theorem xi_sq_le_epsH : sc.xi ^ 2 ≤ sc.epsH := by
  unfold epsH
  have := sc.xi_sq_le_varpi
  have := sc.one_le_CH
  have := sc.varpi_pos
  nlinarith

theorem theta_pos : 0 < sc.theta := by
  unfold theta
  have := sc.epsH_pos
  have := sc.n0_pos
  have := sc.dstar_pos
  positivity

theorem theta_le_epsH : sc.theta ≤ sc.epsH := by
  unfold theta
  rw [div_le_iff₀ sc.dstar_pos]
  have := sc.epsH_pos
  nlinarith [sc.n0_le_dstar]

theorem theta_lt_one : sc.theta < 1 := by
  linarith [sc.theta_le_epsH, sc.epsH_le]

end KLScales

end SqrtDiffusion.Algorithm.V3KL
