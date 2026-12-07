import SqrtDiffusion.Algorithm.V3KLRun
import SqrtDiffusion.Algorithm.V3KLScales
import SqrtDiffusion.Algorithm.V3KLAuxiliaryArith
import SqrtDiffusion.Probability.RareMixture
import SqrtDiffusion.Probability.EventTransfer
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # `thm:kl` from its two inputs (`top_down_proof.tex`, Section 8.1)

`docs/implementation/V3-kl.md`.

The two facts of the proof of Theorem `thm:kl`, stated for run laws (`V3KLRun`):

* `HellingerCapStatement` (`prop:hellinger-cap`): for every cap `W₀ < M ≤ W` the adaptive sampler has
  output law `π̂_M`, query count `𝒬_M` and
  `H²(π_δ, π̂_M) ≤ C₁ [B² ε_sc² + ξ²/W + V₀/(M-W₀)²]` (the last term absent at `M = W`),
  `E 𝒬_M ≤ C₂ [W₀ + √V₀ + M (B² ε_sc² + ξ²/W)]`; its count never exceeds `M`.
* `AuxSamplerStatement` (`prop:auxiliary-kl`): if `KL(q_{u_min}‖N(0,I)) ≤ ε` (`κ₀ ≤ ε`), the auxiliary
  sampler has `KL(π_δ‖𝖲) ≤ C_a (ε + L_u ε_sc²)` and at most `auxCountBound` score evaluations on every
  execution.

`thm_kl_of_inputs` is the assembly: the run law of Algorithm `alg:kl-sampler` is the mixture of the
adaptive run with cap `M_ϖ` and the auxiliary run with `ε = ε_H` (coin flipped before any score
evaluation), with the rare-mixture lemma `klDiv_rareMixture_le`, and the arithmetic of the proof.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `prop:hellinger-cap`: the Hellinger accuracy and the expected count of the adaptive sampler with
a prescribed cap, for every cap `W₀ < M ≤ W`. -/
structure HellingerCapStatement (π : Measure Ω) [IsProbabilityMeasure π]
    (A : ℕ → ProbabilityMeasure (Ω × ℕ)) (sc : KLScales) (C1 C2 : ℝ) : Prop where
  hellinger : ∀ M : ℕ, sc.W0 < M → M ≤ sc.W →
    squaredHellinger π (output (A M : Measure (Ω × ℕ))) ≤
      C1 * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W +
        (if M = sc.W then 0 else sc.V0 / ((M : ℝ) - sc.W0) ^ 2))
  count : ∀ M : ℕ, sc.W0 < M → M ≤ sc.W →
    expectedCount (A M : Measure (Ω × ℕ)) ≤
      ENNReal.ofReal (C2 * (sc.W0 + Real.sqrt sc.V0 +
        M * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W)))
  cap : ∀ M : ℕ, sc.W0 < M → M ≤ sc.W → CountLE (A M : Measure (Ω × ℕ)) M

/-- `prop:auxiliary-kl` for the auxiliary sampler `S` with accuracy `ε` (`ε = ε_H` in
`alg:kl-sampler`); `κ₀` stands for `KL(q_{u_min}‖N(0,I_d))`. -/
structure AuxSamplerStatement (π : Measure Ω) (S : ProbabilityMeasure (Ω × ℕ)) (κ0 : ℝ≥0∞)
    (sc : KLScales) (C Caux Ca ε : ℝ) : Prop where
  kl : κ0 ≤ ENNReal.ofReal ε →
    klDiv π (output (S : Measure (Ω × ℕ))) ≤ ENNReal.ofReal (Ca * (ε + sc.Lu * sc.epsSc ^ 2))
  count : CountLE (S : Measure (Ω × ℕ))
    (auxCountBound C (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) sc.Lu ε)

namespace KLScales

variable (sc : KLScales)

theorem Mvarpi_le_W : (sc.Mvarpi : ℝ) ≤ sc.W := by
  exact_mod_cast min_le_left _ _

private theorem x_pos : sc.W0 < sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi) := by
  have := sc.CM_pos
  have : 0 < Real.sqrt (sc.V0 / sc.varpi) :=
    Real.sqrt_pos.2 (div_pos sc.V0_pos sc.varpi_pos)
  nlinarith

theorem W0_lt_Mvarpi : sc.W0 < sc.Mvarpi := by
  unfold Mvarpi
  rw [Nat.cast_min]
  exact lt_min sc.W0_lt_W (lt_of_lt_of_le sc.x_pos (Nat.le_ceil _))

theorem Mvarpi_le_succ : (sc.Mvarpi : ℝ) ≤ sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi) + 1 := by
  have hx : 0 ≤ sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi) :=
    le_trans sc.W0_nonneg sc.x_pos.le
  have h1 : (sc.Mvarpi : ℝ) ≤ (⌈sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi)⌉₊ : ℝ) := by
    exact_mod_cast min_le_right _ _
  linarith [Nat.ceil_lt_add_one hx]

/-- If the cap is below `W`, then `V₀/(M_ϖ - W₀)² ≤ ϖ/C_M²`. -/
theorem V0_div_le (h : sc.Mvarpi ≠ sc.W) :
    sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2 ≤ sc.varpi / sc.CM ^ 2 := by
  have hlt : sc.Mvarpi < sc.W := lt_of_le_of_ne (min_le_left _ _) h
  have hM : sc.Mvarpi = ⌈sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi)⌉₊ := by
    unfold Mvarpi at hlt ⊢
    exact min_eq_right (by omega)
  have hge : sc.W0 + sc.CM * Real.sqrt (sc.V0 / sc.varpi) ≤ sc.Mvarpi := by
    rw [hM]; exact Nat.le_ceil _
  set s := Real.sqrt (sc.V0 / sc.varpi) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos sc.V0_pos sc.varpi_pos)
  have hss : s ^ 2 = sc.V0 / sc.varpi := Real.sq_sqrt (div_pos sc.V0_pos sc.varpi_pos).le
  have hCM := sc.CM_pos
  have hd : sc.CM * s ≤ (sc.Mvarpi : ℝ) - sc.W0 := by linarith
  have hsq : (sc.CM * s) ^ 2 ≤ ((sc.Mvarpi : ℝ) - sc.W0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hd 2
  have hpos : 0 < (sc.CM * s) ^ 2 := by positivity
  calc sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2 ≤ sc.V0 / (sc.CM * s) ^ 2 :=
        div_le_div_of_nonneg_left sc.V0_pos.le hpos hsq
    _ = sc.varpi / sc.CM ^ 2 := by
        rw [mul_pow, hss]
        field_simp [sc.varpi_pos.ne', sc.V0_pos.ne']

/-- The Hellinger bound of the adaptive branch: with `C₁ (1 + 1/C_M²) ≤ C_H` the bound of
`prop:hellinger-cap` at `M = M_ϖ` is at most `ε_H`. -/
theorem adaptive_hellinger_le {C1 H : ℝ} (hC1 : 0 ≤ C1) (hCH : C1 * (1 + 1 / sc.CM ^ 2) ≤ sc.CH)
    (hH : H ≤ C1 * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W +
      (if sc.Mvarpi = sc.W then 0 else sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2))) :
    H ≤ sc.epsH := by
  have hW1 : (1 : ℝ) ≤ sc.W := by exact_mod_cast sc.one_le_W
  have h1 : sc.B ^ 2 * sc.epsSc ^ 2 ≤ sc.B ^ 2 * sc.epsbar ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sc.epsSc_nonneg sc.epsSc_le 2) (sq_nonneg _)
  have h2 : sc.xi ^ 2 / sc.W ≤ sc.xi ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg sc.xi]
  have hCM2 : 0 < sc.CM ^ 2 := pow_pos sc.CM_pos 2
  have h3 : (if sc.Mvarpi = sc.W then (0 : ℝ) else sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2) ≤
      sc.varpi / sc.CM ^ 2 := by
    split_ifs with h
    · positivity [sc.varpi_pos]
    · exact sc.V0_div_le h
  have hin : sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W +
      (if sc.Mvarpi = sc.W then 0 else sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2) ≤
      (1 + 1 / sc.CM ^ 2) * sc.varpi := by
    have : sc.varpi / sc.CM ^ 2 = 1 / sc.CM ^ 2 * sc.varpi := by ring
    unfold varpi at *
    nlinarith
  have hvp := sc.varpi_pos
  calc H ≤ C1 * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W +
      (if sc.Mvarpi = sc.W then 0 else sc.V0 / ((sc.Mvarpi : ℝ) - sc.W0) ^ 2)) := hH
    _ ≤ C1 * ((1 + 1 / sc.CM ^ 2) * sc.varpi) := mul_le_mul_of_nonneg_left hin hC1
    _ = (C1 * (1 + 1 / sc.CM ^ 2)) * sc.varpi := by ring
    _ ≤ sc.CH * sc.varpi := mul_le_mul_of_nonneg_right hCH hvp.le
    _ = sc.epsH := rfl

/-- The expected count of the adaptive branch is `≤ C₂ (5/2 + C_M/2) n₀ Λ`. -/
theorem adaptive_count_le {C2 : ℝ} (hC2 : 0 ≤ C2) :
    C2 * (sc.W0 + Real.sqrt sc.V0 +
        sc.Mvarpi * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W)) ≤
      C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam := by
  have hW1 : (1 : ℝ) ≤ sc.W := by exact_mod_cast sc.one_le_W
  have hvp := sc.varpi_pos
  have hvp4 := sc.varpi_le
  have ht : sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W ≤ sc.varpi := by
    have h1 : sc.B ^ 2 * sc.epsSc ^ 2 ≤ sc.B ^ 2 * sc.epsbar ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sc.epsSc_nonneg sc.epsSc_le 2) (sq_nonneg _)
    have h2 : sc.xi ^ 2 / sc.W ≤ sc.xi ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg sc.xi]
    unfold varpi
    linarith
  have ht0 : 0 ≤ sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W := by positivity
  set sp := Real.sqrt sc.varpi with hsp
  set sv := Real.sqrt sc.V0 with hsv
  have hsp0 : 0 < sp := Real.sqrt_pos.2 hvp
  have hsp2 : sp ^ 2 = sc.varpi := Real.sq_sqrt hvp.le
  have hsp12 : sp ≤ 1 / 2 := by
    have : sp ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hvp4
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith
  have hsv0 : 0 < sv := Real.sqrt_pos.2 sc.V0_pos
  have hdiv : Real.sqrt (sc.V0 / sc.varpi) = sv / sp := by
    rw [Real.sqrt_div sc.V0_pos.le]
  have hM := sc.Mvarpi_le_succ
  rw [hdiv] at hM
  have hM0 : (0 : ℝ) ≤ sc.Mvarpi := Nat.cast_nonneg _
  have hprod : (sc.Mvarpi : ℝ) * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W) ≤
      (sc.W0 + sc.CM * (sv / sp) + 1) * sc.varpi :=
    calc (sc.Mvarpi : ℝ) * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W)
        ≤ (sc.Mvarpi : ℝ) * sc.varpi := mul_le_mul_of_nonneg_left ht hM0
      _ ≤ (sc.W0 + sc.CM * (sv / sp) + 1) * sc.varpi := mul_le_mul_of_nonneg_right hM hvp.le
  have hcalc : (sc.W0 + sc.CM * (sv / sp) + 1) * sc.varpi =
      (sc.W0 + 1) * sc.varpi + sc.CM * sv * sp := by
    rw [← hsp2]
    field_simp
    ring
  have hcm : sc.CM * sv * sp ≤ sc.CM * sv * (1 / 2) :=
    mul_le_mul_of_nonneg_left hsp12 (by have := sc.CM_pos; positivity)
  have hw1 : (sc.W0 + 1) * sc.varpi ≤ (sc.W0 + 1) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hvp4 (by linarith [sc.W0_nonneg])
  have hn0 := sc.one_le_n0
  have hLam := sc.one_le_Lam
  have hn0L : 1 ≤ sc.n0 * sc.Lam := by nlinarith
  have hW0 := sc.W0_le
  have hV0 := sc.sqrt_V0_le
  have hCM := sc.CM_pos
  have key : sc.W0 + sv + sc.Mvarpi * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W) ≤
      (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam := by
    nlinarith [mul_le_mul_of_nonneg_left hV0 hCM.le]
  calc C2 * (sc.W0 + sv + sc.Mvarpi * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W))
      ≤ C2 * ((5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam) := mul_le_mul_of_nonneg_left key hC2
    _ = C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam := by ring

theorem neg_log_epsH_le : -Real.log sc.epsH ≤ 2 * sc.L0 := by
  have h1 : Real.log (sc.xi ^ 2) ≤ Real.log sc.epsH :=
    Real.log_le_log (pow_pos sc.xi_pos 2) sc.xi_sq_le_epsH
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [sc.neg_log_xi_le]

theorem neg_log_theta_le : -Real.log sc.theta ≤ 3 * sc.L0 := by
  have hn := sc.n0_pos
  have hd := sc.dstar_pos
  have he := sc.epsH_pos
  have hlogn : 0 ≤ Real.log sc.n0 := Real.log_nonneg sc.one_le_n0
  have : Real.log sc.theta = Real.log sc.epsH + Real.log sc.n0 - Real.log sc.dstar := by
    unfold theta
    rw [Real.log_div (by positivity) hd.ne', Real.log_mul he.ne' hn.ne']
  rw [this]
  linarith [sc.neg_log_epsH_le, sc.log_dstar_le]

theorem neg_log_one_sub_theta_le : -Real.log (1 - sc.theta) ≤ 4 / 3 * sc.theta := by
  have h1 := sc.theta_pos
  have h2 : sc.theta ≤ 1 / 4 := sc.theta_le_epsH.trans sc.epsH_le
  have h3 : (1 - sc.theta)⁻¹ ≤ 1 + 4 / 3 * sc.theta := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 (show 0 < 1 - sc.theta by linarith))
  rw [Real.log_inv] at h4
  linarith

/-- The arithmetic of the proof of `thm:kl`: the bound of the rare mixture lemma is
`≤ C 𝔏₀ (ξ² + (d⋆/n₀) 𝔏₀^{2𝗯} ε̄²)` with `C = C_H (21 + C_a (1 + C_u)) C_B²`. -/
theorem kl_arith {Ca : ℝ} (hCa : 0 ≤ Ca) :
    7 * sc.epsH - Real.log (1 - sc.theta) + 4 * sc.epsH * Real.log (1 / sc.theta) +
        Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) ≤
      (sc.CH * (21 + Ca * (1 + sc.Cu)) * sc.CB ^ 2) * sc.L0 *
        (sc.xi ^ 2 + sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2) := by
  have hL0 := sc.one_le_L0
  have hCH := sc.one_le_CH
  have hCB := sc.one_le_CB
  have he := sc.epsH_pos
  have hvp := sc.varpi_pos
  have hCu := sc.Cu_nonneg
  have h1 := sc.neg_log_one_sub_theta_le
  have h2 : Real.log (1 / sc.theta) ≤ 3 * sc.L0 := by
    rw [one_div, Real.log_inv]; exact sc.neg_log_theta_le
  have h3 : sc.theta ≤ sc.epsH := sc.theta_le_epsH
  have hB2 : sc.B ^ 2 * sc.epsbar ^ 2 ≤ sc.varpi := by unfold varpi; nlinarith [sq_nonneg sc.xi]
  have hvpe : sc.varpi ≤ sc.epsH := by
    unfold epsH; nlinarith
  have hLu : sc.Lu * sc.epsSc ^ 2 ≤ sc.Cu * sc.L0 * sc.epsbar ^ 2 :=
    mul_le_mul sc.Lu_le (pow_le_pow_left₀ sc.epsSc_nonneg sc.epsSc_le 2) (sq_nonneg _)
      (by positivity)
  have hLu2 : sc.Cu * sc.L0 * sc.epsbar ^ 2 ≤ sc.Cu * sc.epsH := by
    have : sc.L0 * sc.epsbar ^ 2 ≤ sc.B ^ 2 * sc.epsbar ^ 2 :=
      mul_le_mul_of_nonneg_right sc.L0_le_B_sq (sq_nonneg _)
    have : sc.Cu * (sc.L0 * sc.epsbar ^ 2) ≤ sc.Cu * sc.epsH :=
      mul_le_mul_of_nonneg_left (by linarith) hCu
    linarith
  have hκ : Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) ≤ Ca * (1 + sc.Cu) * sc.epsH := by
    have : sc.epsH + sc.Lu * sc.epsSc ^ 2 ≤ (1 + sc.Cu) * sc.epsH := by nlinarith
    calc Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) ≤ Ca * ((1 + sc.Cu) * sc.epsH) :=
          mul_le_mul_of_nonneg_left this hCa
      _ = Ca * (1 + sc.Cu) * sc.epsH := by ring
  have h4 : 4 * sc.epsH * Real.log (1 / sc.theta) ≤ 12 * sc.L0 * sc.epsH := by
    nlinarith
  have hsum : 7 * sc.epsH - Real.log (1 - sc.theta) + 4 * sc.epsH * Real.log (1 / sc.theta) +
      Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) ≤
      (21 + Ca * (1 + sc.Cu)) * sc.L0 * sc.epsH := by
    have hc : 0 ≤ Ca * (1 + sc.Cu) := by positivity
    have : Ca * (1 + sc.Cu) * sc.epsH ≤ Ca * (1 + sc.Cu) * sc.L0 * sc.epsH := by
      have := mul_le_mul_of_nonneg_right hL0 hc
      nlinarith
    nlinarith
  have hvpB : sc.varpi ≤ sc.CB ^ 2 *
      (sc.xi ^ 2 + sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2) := by
    unfold varpi
    rw [sc.B_sq]
    have h5 : 1 ≤ sc.CB ^ 2 := by nlinarith
    have hq : 0 ≤ sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith [sc.one_le_dstar_div])
        (pow_nonneg (show (0 : ℝ) ≤ sc.L0 by linarith) _)) (sq_nonneg _)
    have e : sc.CB ^ 2 * (sc.dstar / sc.n0) * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2 =
        sc.CB ^ 2 * (sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2) := by ring
    rw [e]
    nlinarith [sq_nonneg sc.xi]
  calc _ ≤ (21 + Ca * (1 + sc.Cu)) * sc.L0 * sc.epsH := hsum
    _ = (21 + Ca * (1 + sc.Cu)) * sc.L0 * (sc.CH * sc.varpi) := rfl
    _ ≤ (21 + Ca * (1 + sc.Cu)) * sc.L0 * (sc.CH * (sc.CB ^ 2 *
          (sc.xi ^ 2 + sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hvpB (by linarith)
    _ = _ := by ring

end KLScales

/-- The constant of `auxCount_le` with `C_e = 2`. -/
def auxCountConst (C Caux Cu : ℝ) : ℝ :=
  (1 + Cu) * (1 + (C + 1) * (C * (1 + (4 * C + Cu + Caux * (2 + Cu + 2) + 2 + 2))) +
    C * (C + 1) * (Caux * (2 + Cu + 2)) *
      (C * (1 + (4 * C + Cu + Caux * (2 + Cu + 2) + 2 + 2))) ^ 2)

theorem auxCountConst_nonneg {C Caux Cu : ℝ} (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCu : 0 ≤ Cu) :
    0 ≤ auxCountConst C Caux Cu := by
  have : 0 ≤ C := by linarith
  unfold auxCountConst
  positivity

/-- **`thm:kl` from `prop:hellinger-cap`, `prop:auxiliary-kl` and `lem:rare-mixture`.**

The run law of Algorithm `alg:kl-sampler` is the mixture, with the coin probability `θ_r`, of the run law
of the adaptive sampler with cap `M_ϖ` and of the auxiliary sampler with `ε = ε_H`.  It satisfies
`KL(π_δ‖π̂_KL) ≤ C 𝔏₀ [ξ² + (d⋆/n₀) 𝔏₀^{2𝗯} ε̄²]`, has at most `C n₀ (Λ + 𝔏₀⁴)` score evaluations in
expectation and at most `C d⋆ (Λ + 𝔏₀⁴)` on every execution (so it terminates on every execution).
The constants are explicit. -/
theorem thm_kl_of_inputs (sc : KLScales) (π : Measure Ω) [IsProbabilityMeasure π] (κ0 : ℝ≥0∞)
    (hκ0 : κ0 ≤ ENNReal.ofReal (sc.xi ^ 2))
    {C1 C2 C Caux Ca : ℝ} (hC1 : 0 ≤ C1) (hCH : C1 * (1 + 1 / sc.CM ^ 2) ≤ sc.CH) (hC2 : 0 ≤ C2)
    (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCa : 0 ≤ Ca)
    (A : ℕ → ProbabilityMeasure (Ω × ℕ)) (hA : HellingerCapStatement π A sc C1 C2)
    (S : ProbabilityMeasure (Ω × ℕ)) (hS : AuxSamplerStatement π S κ0 sc C Caux Ca sc.epsH) :
    IsProbabilityMeasure (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
        (S : Measure (Ω × ℕ)) sc.theta) ∧
      klDiv π (output (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta)) ≤
        ENNReal.ofReal ((sc.CH * (21 + Ca * (1 + sc.Cu)) * sc.CB ^ 2) * sc.L0 *
          (sc.xi ^ 2 + sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2)) ∧
      expectedCount (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta) ≤
        ENNReal.ofReal ((C2 * (5 / 2 + sc.CM / 2) + auxCountConst C Caux sc.Cu / 4) *
          sc.n0 * (sc.Lam + sc.L0 ^ 4)) ∧
      CountLE (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta)
        (max sc.CW (auxCountConst C Caux sc.Cu) * sc.dstar * (sc.Lam + sc.L0 ^ 4)) := by
  have hM1 := sc.W0_lt_Mvarpi
  have hM2 : sc.Mvarpi ≤ sc.W := min_le_left _ _
  have hθ0 := sc.theta_pos
  have hθ1 := sc.theta_lt_one
  have hε0 := sc.epsH_pos
  have hε1 : sc.epsH < 1 := by linarith [sc.epsH_le]
  have hKA := auxCountConst_nonneg hC hCaux sc.Cu_nonneg
  -- the two branches
  have hHel : squaredHellinger π (output (A sc.Mvarpi : Measure (Ω × ℕ))) ≤ sc.epsH :=
    sc.adaptive_hellinger_le hC1 hCH (hA.hellinger _ hM1 hM2)
  have hSkl := hS.kl (hκ0.trans (ENNReal.ofReal_le_ofReal sc.xi_sq_le_epsH))
  have hκnn : 0 ≤ Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) := by
    have := sc.Lu_nonneg
    positivity
  have hKLne : klDiv π (output (S : Measure (Ω × ℕ))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSkl
  have hKLreal : (klDiv π (output (S : Measure (Ω × ℕ)))).toReal ≤
      Ca * (sc.epsH + sc.Lu * sc.epsSc ^ 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSkl
    rwa [ENNReal.toReal_ofReal hκnn] at this
  have hprob : IsProbabilityMeasure (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
      (S : Measure (Ω × ℕ)) sc.theta) :=
    probabilityMixture_isProbabilityMeasure _ _ _ hθ0.le hθ1.le
  have hNaux : auxCountBound C (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu sc.epsH)) sc.Lu
      sc.epsH ≤ auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4 := by
    apply auxCount_le hC hCaux sc.Cu_nonneg (by norm_num : (0 : ℝ) ≤ 2) sc.one_le_dstar
      sc.one_le_L0 sc.log_dstar_le sc.Lu_nonneg sc.Lu_le hε0 hε1 sc.neg_log_epsH_le
  refine ⟨hprob, ?_, ?_, ?_⟩
  · -- KL accuracy
    rw [output_probabilityMixture]
    refine (klDiv_rareMixture_le π _ _ sc.theta sc.epsH _ hθ0 hθ1 hHel hKLne hKLreal).trans ?_
    exact ENNReal.ofReal_le_ofReal (sc.kl_arith hCa)
  · -- expected count
    rw [expectedCount_probabilityMixture]
    have hEA : expectedCount (A sc.Mvarpi : Measure (Ω × ℕ)) ≤
        ENNReal.ofReal (C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam) :=
      (hA.count _ hM1 hM2).trans (ENNReal.ofReal_le_ofReal (sc.adaptive_count_le hC2))
    have hES : expectedCount (S : Measure (Ω × ℕ)) ≤
        ENNReal.ofReal (auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4) :=
      expectedCount_le_of_countLE (hS.count.mono hNaux)
    have h1 : ENNReal.ofReal (1 - sc.theta) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hd := sc.dstar_pos
    have hn := sc.n0_pos
    have hθN : sc.theta * (auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4) ≤
        auxCountConst C Caux sc.Cu / 4 * sc.n0 * sc.L0 ^ 4 := by
      have : sc.theta * (auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4) =
          sc.epsH * (auxCountConst C Caux sc.Cu * sc.n0 * sc.L0 ^ 4) := by
        unfold KLScales.theta
        field_simp
      rw [this]
      have h4 : 0 ≤ auxCountConst C Caux sc.Cu * sc.n0 * sc.L0 ^ 4 := by
        have := sc.one_le_L0
        positivity
      nlinarith [sc.epsH_le]
    calc ENNReal.ofReal (1 - sc.theta) * expectedCount (A sc.Mvarpi : Measure (Ω × ℕ)) +
          ENNReal.ofReal sc.theta * expectedCount (S : Measure (Ω × ℕ))
        ≤ 1 * ENNReal.ofReal (C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam) +
          ENNReal.ofReal sc.theta *
            ENNReal.ofReal (auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4) :=
          add_le_add (mul_le_mul' h1 hEA) (mul_le_mul' le_rfl hES)
      _ = ENNReal.ofReal (C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam) +
          ENNReal.ofReal (sc.theta * (auxCountConst C Caux sc.Cu * sc.dstar * sc.L0 ^ 4)) := by
          rw [one_mul, ENNReal.ofReal_mul hθ0.le]
      _ ≤ ENNReal.ofReal (C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam) +
          ENNReal.ofReal (auxCountConst C Caux sc.Cu / 4 * sc.n0 * sc.L0 ^ 4) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hθN)
      _ = ENNReal.ofReal (C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.Lam +
          auxCountConst C Caux sc.Cu / 4 * sc.n0 * sc.L0 ^ 4) := by
          have := sc.one_le_Lam
          have := sc.n0_pos
          have := sc.CM_pos
          have := sc.one_le_L0
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((C2 * (5 / 2 + sc.CM / 2) + auxCountConst C Caux sc.Cu / 4) *
          sc.n0 * (sc.Lam + sc.L0 ^ 4)) := by
          apply ENNReal.ofReal_le_ofReal
          have := sc.one_le_Lam
          have := sc.n0_pos
          have := sc.CM_pos
          have := sc.one_le_L0
          have h1 : 0 ≤ C2 * (5 / 2 + sc.CM / 2) * sc.n0 * sc.L0 ^ 4 := by positivity
          have h2 : 0 ≤ auxCountConst C Caux sc.Cu / 4 * sc.n0 * sc.Lam := by positivity
          nlinarith
  · -- deterministic count
    have h := countLE_probabilityMixture (θ := sc.theta) (hA.cap _ hM1 hM2)
      (hS.count.mono hNaux)
    refine h.mono (max_le ?_ ?_)
    · have hW := sc.W_le
      have hMW : (sc.Mvarpi : ℝ) ≤ sc.W := by exact_mod_cast hM2
      have hd := sc.dstar_pos
      have := sc.one_le_Lam
      have := sc.one_le_L0
      have hL4 : 0 ≤ sc.L0 ^ 4 := by positivity
      have h1 : sc.CW * (sc.dstar * sc.Lam) ≤ max sc.CW (auxCountConst C Caux sc.Cu) *
          (sc.dstar * sc.Lam) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : 0 ≤ max sc.CW (auxCountConst C Caux sc.Cu) * (sc.dstar * sc.L0 ^ 4) := by
        have := le_trans sc.CW_nonneg (le_max_left sc.CW (auxCountConst C Caux sc.Cu))
        positivity
      nlinarith
    · have hd := sc.dstar_pos
      have := sc.one_le_Lam
      have := sc.one_le_L0
      have h1 : auxCountConst C Caux sc.Cu * (sc.dstar * sc.L0 ^ 4) ≤
          max sc.CW (auxCountConst C Caux sc.Cu) * (sc.dstar * sc.L0 ^ 4) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h2 : 0 ≤ max sc.CW (auxCountConst C Caux sc.Cu) * (sc.dstar * sc.Lam) := by
        have := le_trans sc.CW_nonneg (le_max_left sc.CW (auxCountConst C Caux sc.Cu))
        positivity
      nlinarith

end SqrtDiffusion.Algorithm.V3KL
