import SqrtDiffusion.Parameters.RetainedTrajectoryCalibration
import SqrtDiffusion.Predictor.Retained.Bounds
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveControl

/-! # The scale structure of the retained real-variable comparison (Track D)

Manuscript `main_upper_v2.tex`: `prop:approximate-exact-counterpart` (snapshot 4398), `lem:trajectory-neighborhood`
(3235), `lem:scaled-coefficient-bounds` (3632), `eq:query-density` (`lem:perturbed-euler-density`), and
Appendix `app:parameters`.  Retained analogue of `CoarseTrajectoryScale.lean`: a Prop-valued structure of
elementary scalar facts about the retained schedule (no analytic certificate is a field), the explicit
quantities that the real-variable comparison needs (as `def`s, with no `≲_log`), and the guards proved from
the structure in `RetainedTrajectoryBudget.lean`; the instantiation by the schedule is
`RetainedTrajectorySchedule.lean`.

## Parameters

`J` node count (`J = N + 1`), `b = 𝔏₂`, `d1 = 𝔡₁`, `h` step, `L = L_h` tolerance, `ℓ = Kl 𝔏₁^ml` the generic
loss (every fixed certificate constant and every `𝔏₁^C` of the manuscript's `≲_log` is at most `ℓ`), `Cs = C_*`,
`cρ = c_ρ` (`ρ_J = 1 + c_ρ/J`, `ρ_J^N ≤ e^{c_ρ}`).  `Λ = retainedLebesgue (J-1) = 4 + 2 H_{J-1} ≤ 3J`.

## The quantities (all explicit)

* `Q = 2Jℓ/b`: the budget `n·KL` of the `n = 2J` tested posteriors (per-point KL certificate `≤ ℓ/b`);
* `L_cov = ℓ L`, `D = ℓ d1`: covariance and exponential moment (`eq:exp-moment`, exponent `1/32`) bounds of the
  tested posteriors, the arguments `L, D` of `PositiveTrajectoryTested`; `L_hull = 632 ℓ L = 4 · 158 · L_cov`
  bounds `|C_u(Z_u)|_F` (the hull covariance constant `158` of `positiveTrajectory_hull_control` and `v_u² ≤ 4`);
* `Node = 16 √(C(2) Q ℓ L) = 2 √(64 C(2) Q · L_cov)`: the bound of the centered nodal data
  `|ζ_{u_j}| ≤ 2 √(M L_cov)`, `M ≤ 64 C(2) Q`, of the update (`‖v k‖ ≤ B` in `Predictor/Retained/Bounds.lean`);
* `Coeff = 2 C_* e^{c_ρ} J Λ Node`: the bound of a scaled Chebyshev coefficient `‖β_g‖`
  (`norm_retainedScaledCoefficient_rhoJ_le`), `δ = 6h Coeff ≥ sinh(3h) Coeff`: the displacement
  `|x^{aux} − Z^E(u_+)|`;
* `Dbar = 6D + Q L_cov + δ²` (`positiveTrajectoryBudget`), the common-centre budget.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Posterior

/-- Only elementary scalar facts and the one numerical budget; no analytic certificate is a field. -/
structure RetainedTrajectoryScale (J : ℕ) (b d1 h L ℓ Cs cρ : ℝ) : Prop where
  nodes : 2 ≤ J
  intrinsic : 1 ≤ d1
  step_pos : 0 < h
  loss : 1 ≤ ℓ
  tolerance_one : 1 ≤ L
  aux_scale : 4 ≤ Cs
  rho_nonneg : 0 ≤ cρ
  step : h ≤ 1 / b ^ 7
  product : h * L ≤ 1 / b ^ 4
  step_square : h ^ 2 * d1 ≤ 1 / b ^ 13
  budget : retainedTrajScaleB Cs cρ * (ℓ ^ 2 * (J : ℝ) ^ 6) ≤ b

/-- `Λ = 4 + 2 H_{J-1}`, the Lebesgue-type constant of the retained operator on `N = J - 1`. -/
def retainedTrajScaleLam (J : ℕ) : ℝ := Predictor.retainedLebesgue (J - 1)

/-- The real nodal constant `Λ² e^h` of `eq:picard-real-operator` (`retainedOperatorConstant`). -/
def retainedTrajScaleKop (J : ℕ) (h : ℝ) : ℝ := Predictor.retainedOperatorConstant (J - 1) h

/-- `n·KL` budget `Q = 2Jℓ/b` of the `2J` tested posteriors. -/
def retainedTrajScaleQ (J : ℕ) (b ℓ : ℝ) : ℝ := 2 * J * ℓ / b

/-- Bound `632 ℓ L = 4·158·(ℓ L)` of `|C_u(Z_u)|_F` along the hull. -/
def retainedTrajScaleHullCov (ℓ L : ℝ) : ℝ := 632 * (ℓ * L)

/-- Bound of the centered nodal data: `Node = 16 √(C(2) Q ℓ L)`. -/
def retainedTrajScaleNode (J : ℕ) (b ℓ L : ℝ) : ℝ :=
  16 * Real.sqrt (interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ * (ℓ * L))

/-- Bound `2 C_* e^{c_ρ} J Λ Node` of every scaled Chebyshev coefficient at `ρ_J`. -/
def retainedTrajScaleCoeff (J : ℕ) (b ℓ L Cs cρ : ℝ) : ℝ :=
  2 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J * retainedTrajScaleNode J b ℓ L

/-- The auxiliary displacement bound `δ = 6h · Coeff ≥ sinh(3h) · Coeff = ω_{u_+}|β_g|`. -/
def retainedTrajScaleDelta (J : ℕ) (b ℓ h L Cs cρ : ℝ) : ℝ :=
  6 * h * retainedTrajScaleCoeff J b ℓ L Cs cρ

/-- The common-centre budget `Dbar = 6D + Q L_cov + δ²` of `PositiveTrajectoryTested`. -/
def retainedTrajScaleDbar (J : ℕ) (b d1 h L ℓ Cs cρ : ℝ) : ℝ :=
  positiveTrajectoryBudget (ℓ * L) (ℓ * d1) (retainedTrajScaleQ J b ℓ)
    (retainedTrajScaleDelta J b ℓ h L Cs cρ)

/-- The operator-norm deviation bound `((e^h-1)L + κ(1+e^h))/(1-κ)` of
`norm_retainedJacobian_sub_one_le` with `L = L_hull`, `κ = Λ²e^h h L_hull`. -/
def retainedTrajScaleOpDev (J : ℕ) (h ℓ L : ℝ) : ℝ :=
  ((Real.exp h - 1) * retainedTrajScaleHullCov ℓ L +
      retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L * (1 + Real.exp h)) /
    (1 - retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L)

/-- The Frobenius deviation bound of `retainedJacobian_frobenius_sub_euler_le` with
`L_op = L_F = L_hull`: `|D_zZ^{[k]} − I − (v−1)C_s|_F ≤ κ(1 + OpDev + e^h)`. -/
def retainedTrajScaleFrobDev (J : ℕ) (h ℓ L : ℝ) : ℝ :=
  retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L *
    (1 + retainedTrajScaleOpDev J h ℓ L + Real.exp h)

/-- Bound `Λ² e^h h (10/3) L_hull` of `|D_zΔ|_F` at a candidate value `Δ = 𝒰ζ`
(`|D_zζ|_F ≤ (10/3) L_hull`). -/
def retainedTrajScaleCandJac (J : ℕ) (h ℓ L : ℝ) : ℝ :=
  retainedTrajScaleKop J h * h * ((10 / 3) * retainedTrajScaleHullCov ℓ L)

/-- Bound `6h · 2 C_* e^{c_ρ} J Λ (10/3) L_hull` of `|D_zΔ|_F` at an auxiliary point
(`Δ = ±θ ω_{u_+} β_g`, `|D_zβ_g|_F ≲ L_hull`). -/
def retainedTrajScaleAuxJac (J : ℕ) (h ℓ L Cs cρ : ℝ) : ℝ :=
  6 * h * (2 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J *
    ((10 / 3) * retainedTrajScaleHullCov ℓ L))

/-- The Loewner constant `2048 C(2) (C_* e^{c_ρ})² J³ Λ² ℓ / b` of
`β_g β_gᵀ ⪯ Loewner · C_s` (`eq:scaled-coefficient-bounds`, last bound). -/
def retainedTrajScaleLoewner (J : ℕ) (b ℓ Cs cρ : ℝ) : ℝ :=
  2048 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 * (J : ℝ) ^ 3 *
    retainedTrajScaleLam J ^ 2 * ℓ / b

/-- Bound of the trace combination `|r_s·ζ_u − tr D_zζ_u|` at the nodes (`eq:trace-bound`, explicit
terms of `eq:trace-identity`): `2ℓQ/h` from `(v/(v-1)) 𝒥_u` with the time-resolved Jeffreys bound
`𝒥_u ≤ ℓ Q (u−s)/h` and `v/(v−1) ≤ 2/(u−s)` (the manuscript's `|𝒥_u| ≲_log |u−s|/(h𝔏₂)`, `Q = 2Jℓ/b`),
`Node²` from `|ζ|²`, `2 Λ²e^h Node²` from `(v/(v-1))|Δ_u||ζ|`, `1000 h Dbar` from
`(v-1)/(2v)(tr C_u + v² tr C_s)` and `L_hull (2h L_hull + FrobDev)` from `tr[C_u(D_zZ − I)]`. -/
def retainedTrajScaleTrace (J : ℕ) (b d1 h L ℓ Cs cρ : ℝ) : ℝ :=
  2 * ℓ * retainedTrajScaleQ J b ℓ / h + retainedTrajScaleNode J b ℓ L ^ 2 +
    2 * retainedTrajScaleKop J h * retainedTrajScaleNode J b ℓ L ^ 2 +
    1000 * h * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ +
    retainedTrajScaleHullCov ℓ L *
      (2 * h * retainedTrajScaleHullCov ℓ L + retainedTrajScaleFrobDev J h ℓ L)

/-- `|r_s·Δ − tr D_zΔ|` at an auxiliary point: `6h · 2 C_* e^{c_ρ} J Λ · Trace`. -/
def retainedTrajScaleTraceDisp (J : ℕ) (b d1 h L ℓ Cs cρ : ℝ) : ℝ :=
  6 * h * (2 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J *
    retainedTrajScaleTrace J b d1 h L ℓ Cs cρ)

namespace RetainedTrajectoryScale
variable {J : ℕ} {b d1 h L ℓ Cs cρ : ℝ} (p : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ)
include p

theorem J_real : 2 ≤ (J : ℝ) := by exact_mod_cast p.nodes

theorem J_pos : 0 < (J : ℝ) := by have := p.J_real; linarith

theorem exp_ge : 1 ≤ Real.exp cρ := Real.one_le_exp p.rho_nonneg

theorem S_ge : 4 ≤ Cs * Real.exp cρ := by
  have h1 := p.exp_ge
  have h2 := p.aux_scale
  nlinarith

theorem b_ge : 64 * retainedTrajScaleB Cs cρ ≤ b := by
  have hJ : (64 : ℝ) ≤ (J : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) p.J_real 6
    norm_num at this
    exact this
  have hl : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ p.loss
  have hB := retainedTrajScaleB_nonneg Cs cρ
  have h1 : 64 ≤ ℓ ^ 2 * (J : ℝ) ^ 6 := by nlinarith
  nlinarith [p.budget]

theorem b_big : (64000000000000 : ℝ) ≤ b := by
  have := p.b_ge
  have := (retainedTrajScaleB_terms Cs cρ).1
  linarith

theorem b_pos : 0 < b := lt_of_lt_of_le (by norm_num) p.b_big

theorem one_le_b : 1 ≤ b := le_trans (by norm_num) p.b_big

/-- The master smallness bound: `10^12 · C(2) (C_* e^{c_ρ})² ℓ² J⁶ ≤ b`. -/
theorem master : 1000000000000 * (interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 *
    (ℓ ^ 2 * (J : ℝ) ^ 6)) ≤ b := by
  have h3 := (retainedTrajScaleB_terms Cs cρ).2.2.1
  have hnn : 0 ≤ ℓ ^ 2 * (J : ℝ) ^ 6 := by positivity
  have := mul_le_mul_of_nonneg_right h3 hnn
  nlinarith [p.budget]

/-- Every monomial `C(2)^a S^e ℓ^c J^k` with `a ≤ 1, e ≤ 2, c ≤ 2, k ≤ 6` (`S = C_* e^{c_ρ}`) is at
most `b/10^12`. -/
theorem mono_le (a e c k : ℕ) (ha : a ≤ 1) (he : e ≤ 2) (hc : c ≤ 2) (hk : k ≤ 6) :
    1000000000000 * (interpolationRemainderConstant 2 ^ a * (Cs * Real.exp cρ) ^ e * ℓ ^ c *
      (J : ℝ) ^ k) ≤ b := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) p.master
  have hC := one_le_interpolationRemainderConstant_two
  have hS : 1 ≤ Cs * Real.exp cρ := by linarith [p.S_ge]
  have hl := p.loss
  have hJ : 1 ≤ (J : ℝ) := by linarith [p.J_real]
  have h1 : interpolationRemainderConstant 2 ^ a ≤ interpolationRemainderConstant 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simpa using hC
    · simp
  have h2 : (Cs * Real.exp cρ) ^ e ≤ (Cs * Real.exp cρ) ^ 2 := pow_le_pow_right₀ hS he
  have h3 : ℓ ^ c ≤ ℓ ^ 2 := pow_le_pow_right₀ hl hc
  have h4 : (J : ℝ) ^ k ≤ (J : ℝ) ^ 6 := pow_le_pow_right₀ hJ hk
  have hn1 : 0 ≤ interpolationRemainderConstant 2 ^ a := by positivity
  have hn2 : 0 ≤ (Cs * Real.exp cρ) ^ e := by positivity
  have hn3 : 0 ≤ ℓ ^ c := by positivity
  calc interpolationRemainderConstant 2 ^ a * (Cs * Real.exp cρ) ^ e * ℓ ^ c * (J : ℝ) ^ k
      ≤ interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 6 := by
        gcongr
    _ = _ := by ring

end RetainedTrajectoryScale
end SqrtDiffusion.Parameters
