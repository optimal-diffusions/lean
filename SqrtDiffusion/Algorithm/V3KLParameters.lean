import SqrtDiffusion.Algorithm.V3KL
import SqrtDiffusion.Parameters.ReservationLogBounds
import SqrtDiffusion.Parameters.ScheduleScaleBounds
import SqrtDiffusion.Algorithm.Execution.InitializationBudget

/-! # The scalar data of `thm:kl` from the parameter definitions
(`top_down_proof.tex`, Section 4.5 and Section 8)

`docs/implementation/V3-kl.md`.

For `p = s.common` (`Parameters.Common`) and the reference schedule `s` (`Parameters.ReferenceSchedule`,
complexity parameter `n₀`), `KLScales.ofParameters` instantiates `KLScales` with
`d⋆`, `n₀`, `ξ`, `𝔏₀ = p.L0`, `L_u = u_max - u_min`, `W = p.W`.  The elementary facts about them are
discharged from `Parameters`:

* `1 ≤ 𝔏₀` (`one_lt_L0`), `log d⋆ ≤ log d ≤ 𝔏₀` and `-log ξ ≤ 𝔏₀` (`reservation_log_inputs`);
* `L_u ≤ C_u 𝔏₀` with `C_u = (C_T + C_{𝔏₂} + C_W + 8) C_{𝔏₁}`
  (`reservation_window_le_linear`);
* `W ≤ 4 d⋆ 𝔏₁^{C_{𝔏₂} + C_W + 1} ≤ 4 d⋆ 𝔏₂^k` (`reservation_W_lt_twice`), for `k` with
  `C_{𝔏₂} + C_W + 1 ≤ C_{𝔏₂} k`.

The remaining hypotheses are those of the document: Claim `claim:count` (`W₀ ≤ n₀ 𝔏₂^k`,
`V₀ = d⋆ 𝔏₂^k`, `W₀ < W`), the assumptions on the constants, and the smallness condition of `thm:kl`.
The initialization bound `KL(q_{u_min}‖N(0,I)) ≤ ξ²/(2 C_T W)` is
`Execution.klDiv_initialization_original_coefficient`; `initialization_le_xi_sq` records that it is `≤ ξ²`.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

open SqrtDiffusion.Parameters

section Facts

variable (p : Common)

theorem log_dstar_le_L0 : Real.log p.problem.dstar ≤ p.L0 := by
  have h := Real.log_le_log (by linarith [p.problem.one_le_dstar]) p.problem.dstar_le_d
  exact h.trans p.reservation_log_inputs.1

theorem d1_le : p.d1 ≤ 2 * p.problem.dstar * p.L1 := by
  have h1 := p.problem.one_le_dstar
  have h2 := p.one_lt_L1
  unfold Common.d1
  nlinarith

/-- `W ≤ 4 d⋆ 𝔏₁^{C_{𝔏₂} + C_W + 1}`. -/
theorem W_le_four :
    (p.W : ℝ) ≤ 4 * p.problem.dstar * p.L1 ^ (p.constants.CL2 + p.constants.CW + 1) := by
  have h1 := p.reservation_W_lt_twice
  have hL1 := p.L1_pos
  have hL1one := p.one_lt_L1
  have hd := d1_le p
  have hd2 : p.d2 = p.L1 ^ p.constants.CL2 * p.d1 := rfl
  have hpow : 0 ≤ p.L1 ^ p.constants.CW := by positivity
  have hpow2 : 0 ≤ p.L1 ^ p.constants.CL2 := by positivity
  have e : 4 * p.problem.dstar * p.L1 ^ (p.constants.CL2 + p.constants.CW + 1) =
      2 * ((p.L1 ^ p.constants.CL2) * (2 * p.problem.dstar * p.L1) * p.L1 ^ p.constants.CW) := by
    ring
  rw [e]
  have : p.d2 * p.L1 ^ p.constants.CW ≤
      (p.L1 ^ p.constants.CL2) * (2 * p.problem.dstar * p.L1) * p.L1 ^ p.constants.CW := by
    rw [hd2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hpow2) hpow
  linarith

theorem L2_pow_ge_one (k : ℕ) : 1 ≤ p.L2 ^ k := one_le_pow₀ p.one_lt_L2.le

end Facts

/-- The initialization bound is at most `ξ²`. -/
theorem initialization_le_xi_sq (p : Common) :
    ENNReal.ofReal (p.problem.xi ^ 2 / (2 * p.constants.CT * (p.W : ℝ))) ≤
      ENNReal.ofReal (p.problem.xi ^ 2) := by
  apply ENNReal.ofReal_le_ofReal
  have hW : (1 : ℝ) ≤ p.W := by exact_mod_cast p.W_pos
  have hCT := p.constants.one_le_CT
  have h2 : (1 : ℝ) ≤ 2 * p.constants.CT * (p.W : ℝ) := by nlinarith
  calc p.problem.xi ^ 2 / (2 * p.constants.CT * (p.W : ℝ))
      ≤ p.problem.xi ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) one_pos h2
    _ = p.problem.xi ^ 2 := div_one _

/-- The scalar data of `thm:kl` for the reference schedule `s`: the logarithmic factor of
Claim `claim:count` is `Λ = 𝔏₂^k`, the full allowance is `W ≤ 4 d⋆ 𝔏₂^k`, `V₀ = d⋆ 𝔏₂^k`. -/
def KLScales.ofParameters {c : Constants} {data : ProblemData} (s : ReferenceSchedule c data)
    (epsbar epsSc W0 V0 CB CH CM : ℝ) (b k : ℕ)
    (hεsc : 0 ≤ epsSc) (hεle : epsSc ≤ epsbar) (hCB : 1 ≤ CB) (hb : 1 ≤ b) (hCH : 1 ≤ CH)
    (hCM : 0 < CM) (hW0 : 0 ≤ W0) (hW0W : W0 < (s.common.W : ℝ))
    (hW0n : W0 ≤ s.n0 * s.common.L2 ^ k) (hV0 : V0 = data.dstar * s.common.L2 ^ k)
    (hk : c.CL2 + c.CW + 1 ≤ c.CL2 * k)
    (hsmall : CH * (data.xi ^ 2 + (CB * Real.sqrt (data.dstar / s.n0) * s.common.L0 ^ b) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4) : KLScales where
  dstar := data.dstar
  n0 := s.n0
  xi := data.xi
  epsbar := epsbar
  epsSc := epsSc
  L0 := s.common.L0
  Lu := s.common.uMax - s.common.uMin
  W0 := W0
  V0 := V0
  Lam := s.common.L2 ^ k
  W := s.common.W
  b := b
  CB := CB
  CH := CH
  CM := CM
  Cu := (c.CT + c.CL2 + c.CW + 8) * c.CL1
  CW := 4
  xi_pos := data.xi_pos
  xi_lt := data.xi_lt_quarter
  one_le_dstar := data.one_le_dstar
  sqrt_dstar_le := s.sqrt_dstar_le
  n0_le_dstar := s.n0_le_dstar
  one_le_L0 := s.common.one_lt_L0.le
  log_dstar_le := log_dstar_le_L0 s.common
  neg_log_xi_le := s.common.reservation_log_inputs.2.1
  Lu_nonneg := by linarith [s.common.uMin_lt_uMax]
  Lu_le := by
    have h := s.common.reservation_window_le_linear
    have e : s.common.L1 = c.CL1 * s.common.L0 := rfl
    rw [e] at h
    calc _ ≤ (c.CT + c.CL2 + c.CW + 8) * (c.CL1 * s.common.L0) := h
      _ = _ := by ring
  Cu_nonneg := by
    have := c.one_le_CL1
    have := c.one_le_CT
    positivity
  epsSc_nonneg := hεsc
  epsSc_le := hεle
  one_le_CB := hCB
  one_le_b := hb
  one_le_CH := hCH
  CM_pos := hCM
  one_le_W := s.common.W_pos
  W0_nonneg := hW0
  W0_lt_W := hW0W
  V0_pos := by
    rw [hV0]
    have h1 := data.one_le_dstar
    have h2 := L2_pow_ge_one s.common k
    exact mul_pos (by linarith) (by linarith)
  one_le_Lam := L2_pow_ge_one s.common k
  W0_le := hW0n
  sqrt_V0_le := by
    rw [hV0]
    have hL := L2_pow_ge_one s.common k
    have hd := data.one_le_dstar
    have hn := s.sqrt_dstar_le
    have hsq : Real.sqrt (s.common.L2 ^ k) ≤ s.common.L2 ^ k := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    rw [Real.sqrt_mul (by linarith)]
    exact mul_le_mul hn hsq (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg data.dstar])
  W_le := by
    have h1 := W_le_four s.common
    have h2 : s.common.L1 ^ (c.CL2 + c.CW + 1) ≤ s.common.L2 ^ k := by
      have : s.common.L2 ^ k = s.common.L1 ^ (c.CL2 * k) := by
        change (s.common.L1 ^ c.CL2) ^ k = _
        rw [← pow_mul]
      rw [this]
      exact pow_le_pow_right₀ s.common.one_lt_L1.le hk
    have hd := data.one_le_dstar
    calc (s.common.W : ℝ) ≤ 4 * data.dstar * s.common.L1 ^ (c.CL2 + c.CW + 1) := h1
      _ ≤ 4 * data.dstar * s.common.L2 ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  CW_nonneg := by norm_num
  small := hsmall

/-- The logarithmic factor `Λ = 𝔏₂^k` in powers of `𝔏₀`:
`𝔏₂^k + 𝔏₀⁴ ≤ (C_{𝔏₁}^{C_{𝔏₂} k} + 1) 𝔏₀^{C_{𝔏₂} k + 4}`. -/
theorem Lam_add_le (p : Common) (k : ℕ) :
    p.L2 ^ k + p.L0 ^ 4 ≤
      (p.constants.CL1 ^ (p.constants.CL2 * k) + 1) * p.L0 ^ (p.constants.CL2 * k + 4) := by
  have hL0 := p.one_lt_L0.le
  have hC1 : 1 ≤ p.constants.CL1 := p.constants.one_le_CL1
  have e : p.L2 ^ k = p.constants.CL1 ^ (p.constants.CL2 * k) * p.L0 ^ (p.constants.CL2 * k) := by
    change ((p.constants.CL1 * p.L0) ^ p.constants.CL2) ^ k = _
    rw [← pow_mul, mul_pow]
  have h1 : p.L0 ^ (p.constants.CL2 * k) ≤ p.L0 ^ (p.constants.CL2 * k + 4) :=
    pow_le_pow_right₀ hL0 (by omega)
  have h2 : p.L0 ^ 4 ≤ p.L0 ^ (p.constants.CL2 * k + 4) :=
    pow_le_pow_right₀ hL0 (by omega)
  have h3 : 0 ≤ p.constants.CL1 ^ (p.constants.CL2 * k) := by positivity
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-- **`thm:kl` for the reference schedule**: the conclusion of `thm_kl_of_inputs` for the scalar data
`KLScales.ofParameters`, with the polylogarithmic factors written in powers of `𝔏₀ = p.L0`
(`c = C_{𝔏₂} k + 4`).  `A` and `S` are the run laws of the adaptive and the auxiliary sampler,
satisfying `prop:hellinger-cap` and `prop:auxiliary-kl`. -/
theorem thm_kl_of_parameters {c : Constants} {data : ProblemData} (s : ReferenceSchedule c data)
    (epsbar epsSc W0 V0 CB CH CM : ℝ) (b k : ℕ)
    (hεsc : 0 ≤ epsSc) (hεle : epsSc ≤ epsbar) (hCB : 1 ≤ CB) (hb : 1 ≤ b) (hCH : 1 ≤ CH)
    (hCM : 0 < CM) (hW0 : 0 ≤ W0) (hW0W : W0 < (s.common.W : ℝ))
    (hW0n : W0 ≤ s.n0 * s.common.L2 ^ k) (hV0 : V0 = data.dstar * s.common.L2 ^ k)
    (hk : c.CL2 + c.CW + 1 ≤ c.CL2 * k)
    (hsmall : CH * (data.xi ^ 2 + (CB * Real.sqrt (data.dstar / s.n0) * s.common.L0 ^ b) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (κ0 : ℝ≥0∞)
    (hκ0 : κ0 ≤ ENNReal.ofReal (data.xi ^ 2))
    {C1 C2 C Caux Ca : ℝ}
    (hC1 : 0 ≤ C1) (hCHC : C1 * (1 + 1 / CM ^ 2) ≤ CH) (hC2 : 0 ≤ C2)
    (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCa : 0 ≤ Ca)
    (A : ℕ → ProbabilityMeasure (Ω × ℕ))
    (hA : HellingerCapStatement π A (KLScales.ofParameters s epsbar epsSc W0 V0 CB CH CM b k hεsc
      hεle hCB hb hCH hCM hW0 hW0W hW0n hV0 hk hsmall) C1 C2)
    (S : ProbabilityMeasure (Ω × ℕ))
    (hS : AuxSamplerStatement π S κ0 (KLScales.ofParameters s epsbar epsSc W0 V0 CB CH CM b k hεsc
      hεle hCB hb hCH hCM hW0 hW0W hW0n hV0 hk hsmall) C Caux Ca
      (KLScales.ofParameters s epsbar epsSc W0 V0 CB CH CM b k hεsc
        hεle hCB hb hCH hCM hW0 hW0W hW0n hV0 hk hsmall).epsH) :
    let sc := KLScales.ofParameters s epsbar epsSc W0 V0 CB CH CM b k hεsc
      hεle hCB hb hCH hCM hW0 hW0W hW0n hV0 hk hsmall
    let run := probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ)) (S : Measure (Ω × ℕ)) sc.theta
    IsProbabilityMeasure run ∧
      klDiv π (output run) ≤ ENNReal.ofReal ((CH * (21 + Ca * (1 + sc.Cu)) * CB ^ 2) * s.common.L0 *
        (data.xi ^ 2 + data.dstar / s.n0 * s.common.L0 ^ (2 * b) * epsbar ^ 2)) ∧
      expectedCount run ≤ ENNReal.ofReal
        ((C2 * (5 / 2 + CM / 2) + auxCountConst C Caux sc.Cu / 4) *
          (c.CL1 ^ (c.CL2 * k) + 1) * s.n0 * s.common.L0 ^ (c.CL2 * k + 4)) ∧
      CountLE run (max 4 (auxCountConst C Caux sc.Cu) * (c.CL1 ^ (c.CL2 * k) + 1) * data.dstar *
        s.common.L0 ^ (c.CL2 * k + 4)) := by
  intro sc run
  obtain ⟨h1, h2, h3, h4⟩ := thm_kl_of_inputs sc π κ0 hκ0 hC1 hCHC hC2 hC hCaux hCa A hA S hS
  have hlam := Lam_add_le s.common k
  have hn := sc.n0_pos
  have hd := sc.dstar_pos
  have hKA := auxCountConst_nonneg hC hCaux sc.Cu_nonneg
  refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_), h4.mono ?_⟩
  · have hCe : 0 ≤ C2 * (5 / 2 + CM / 2) + auxCountConst C Caux sc.Cu / 4 := by positivity
    have : sc.Lam + sc.L0 ^ 4 ≤ (c.CL1 ^ (c.CL2 * k) + 1) * s.common.L0 ^ (c.CL2 * k + 4) := hlam
    calc (C2 * (5 / 2 + sc.CM / 2) + auxCountConst C Caux sc.Cu / 4) * sc.n0 *
          (sc.Lam + sc.L0 ^ 4)
        ≤ (C2 * (5 / 2 + CM / 2) + auxCountConst C Caux sc.Cu / 4) * sc.n0 *
          ((c.CL1 ^ (c.CL2 * k) + 1) * s.common.L0 ^ (c.CL2 * k + 4)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by
          have e1 : sc.n0 = s.n0 := rfl
          rw [e1]
          ring
  · have hmax : max sc.CW (auxCountConst C Caux sc.Cu) ≤ max 4 (auxCountConst C Caux sc.Cu) := by
      refine max_le ?_ (le_max_right _ _)
      exact (le_of_eq (show sc.CW = 4 from rfl)).trans (le_max_left _ _)
    have : sc.Lam + sc.L0 ^ 4 ≤ (c.CL1 ^ (c.CL2 * k) + 1) * s.common.L0 ^ (c.CL2 * k + 4) := hlam
    have h0 : 0 ≤ max sc.CW (auxCountConst C Caux sc.Cu) :=
      le_trans sc.CW_nonneg (le_max_left _ _)
    calc max sc.CW (auxCountConst C Caux sc.Cu) * sc.dstar * (sc.Lam + sc.L0 ^ 4)
        ≤ max 4 (auxCountConst C Caux sc.Cu) * sc.dstar *
          ((c.CL1 ^ (c.CL2 * k) + 1) * s.common.L0 ^ (c.CL2 * k + 4)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmax hd.le) this
            (add_nonneg (by linarith [sc.one_le_Lam]) (pow_nonneg (by linarith [sc.one_le_L0]) _))
          exact mul_nonneg (le_trans h0 hmax) hd.le
      _ = _ := by
          have e1 : sc.dstar = data.dstar := rfl
          rw [e1]
          ring

end SqrtDiffusion.Algorithm.V3KL
