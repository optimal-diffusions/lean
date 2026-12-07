import SqrtDiffusion.Parameters.V3ArithTail
import SqrtDiffusion.Algorithm.V3KLParameters
import SqrtDiffusion.Parameters.V3ArithMain

/-! # The scalar data of `thm:kl` from the table -/

noncomputable section
open Finset
namespace SqrtDiffusion.Algorithm
namespace V3GridSchedule
open SqrtDiffusion.Parameters
variable {c : Constants} {data : ProblemData} (p : ReferenceSchedule c data)

/-- **`A_loc · (N_b + #coarse) < W`**: the strict form of `full_allowance_le` (the same proof, keeping the strict inequality of `potential_count_lt`). -/
theorem A_Ntot_lt_W (hcal : FullReservationCalibration c) :
    p.common.localAllowance * (((V3Grid.ofReference p).boundaryCount : ℝ) +
        ((V3Grid.ofReference p).coarse.card : ℝ)) < (p.common.W : ℝ) := by
  set G := V3Grid.ofReference p with hG
  obtain ⟨hW, hL⟩ := hcal
  have hn1 := one_le_n0 p
  have hL1 : 1 < p.common.L1 := p.common.one_lt_L1
  have hL0 : 1 < p.common.L0 := p.common.one_lt_L0
  have hCL1 : 8 * (c.CT + (c.CW : ℝ) + (c.CL2 : ℝ) + 10) ≤ p.common.L1 := by
    have : p.common.L1 = c.CL1 * p.common.L0 := rfl
    have h1 : c.CL1 ≤ p.common.L1 := by
      rw [this]; nlinarith [c.one_le_CL1]
    exact hL.trans h1
  set B : ℝ := c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8 with hB
  have hB0 : 0 < B := by have := c.one_le_CT; positivity
  have hBL : 3 * B + 5 ≤ p.common.L1 := by
    have := c.one_le_CT; nlinarith
  have hcount := potential_count_lt p
  have hspan : G.span ≤ B * p.common.L1 := span_le p
  have h1F : 1 / p.hF = p.common.L2 ^ 4 * p.common.d2 := by
    unfold ReferenceSchedule.hF; simp
  have hF0 := p.hF_pos
  have hd1 : data.dstar + p.common.L1 = p.common.d1 := rfl
  have hn0_le : p.n0 ≤ p.common.d2 := by
    have h1 : p.n0 ≤ data.dstar := p.n0_le_dstar
    have h2 : data.dstar ≤ p.common.d1 := by
      have := p.common.L1_pos; linarith
    have h3 : p.common.d1 ≤ p.common.d2 := by
      have : p.common.d2 = p.common.L2 * p.common.d1 := rfl
      have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
      have := p.common.d1_pos
      nlinarith
    linarith
  have hd2pos := p.common.d2_pos
  have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
  have hL2p : 0 < p.common.L2 := p.common.L2_pos
  -- N_tot < 2 span L2^4 d2 + 4 d2 + 1 ≤ (2 B + 5) L1 L2^4 d2
  have hN : ((G.boundaryCount : ℝ) + (G.coarse.card : ℝ)) <
      (3 * B + 5) * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
    have e : 2 * G.span / p.hF = 2 * G.span * (p.common.L2 ^ 4 * p.common.d2) := by
      rw [div_eq_mul_one_div, h1F]
    rw [e] at hcount
    have hq : 1 ≤ p.common.L2 ^ 4 := one_le_pow₀ hL2
    have hX : 1 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by
      have : 1 ≤ p.common.L2 ^ 4 * p.common.d2 := by nlinarith [p.common.one_lt_d2]
      nlinarith
    have hY : 0 ≤ p.common.L2 ^ 4 * p.common.d2 := by positivity
    have h2 : 2 * G.span * (p.common.L2 ^ 4 * p.common.d2) ≤
        2 * B * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
      have := mul_le_mul_of_nonneg_right hspan hY
      nlinarith
    have h3 : 4 * p.n0 + 1 ≤ 5 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
      have : p.n0 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by nlinarith
      nlinarith
    nlinarith
  have hWb := (p.common.W_bounds).1
  have hA0 := p.common.localAllowance_pos
  calc p.common.localAllowance * ((G.boundaryCount : ℝ) + (G.coarse.card : ℝ))
      < p.common.localAllowance * ((3 * B + 5) * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) :=
        mul_lt_mul_of_pos_left hN hA0
    _ ≤ p.common.localAllowance * (p.common.L1 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) := by
        apply mul_le_mul_of_nonneg_left _ hA0.le
        have : 0 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by positivity
        nlinarith
    _ ≤ p.common.d2 * p.common.L1 ^ c.CW := by
        have hexp : c.Cloc + 1 + 4 * c.CL2 + 1 ≤ c.CW := by omega
        have e : p.common.localAllowance * (p.common.L1 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) =
            p.common.d2 * p.common.L1 ^ (c.Cloc + 1 + 4 * c.CL2 + 1) := by
          simp only [Parameters.Common.localAllowance, Parameters.Common.L2]
          have e1 : p.common.constants.Cloc = c.Cloc := rfl
          have e2 : p.common.constants.CL2 = c.CL2 := rfl
          rw [e1, e2, pow_add, pow_add, pow_add, pow_mul]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1.le hexp) hd2pos.le
    _ ≤ (p.common.W : ℝ) := hWb


theorem rootCount_le_card (G : V3Grid) : G.rootCount ≤ G.coarse.card := by
  by_cases hf : G.hF < G.hC
  · have h0 : 0 < G.fineDepth := (G.lt_fineDepth_iff 0).2 (by rw [G.mesh_zero]; exact hf)
    rw [V3Grid.card_coarse]
    have := Finset.single_le_sum (f := fun i => G.rootCount * 2 ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 h0)
    simpa using this
  · have : G.rootCount = 0 := by unfold V3Grid.rootCount; simp [hf]
    omega

/-- **`W₀ < W`**: `W₀ = A_loc · #(initial partition) ≤ A_loc (N_b + #coarse) < W`. -/
theorem W0_lt_W (hcal : FullReservationCalibration c) :
    (V3Grid.ofReference p).W0 p.common.localAllowance < (p.common.W : ℝ) := by
  set G := V3Grid.ofReference p with hG
  have h1 := A_Ntot_lt_W p hcal
  have h2 : (G.initialCount : ℝ) ≤ (G.boundaryCount : ℝ) + (G.coarse.card : ℝ) := by
    have := rootCount_le_card G
    have e : (G.initialCount : ℝ) = (G.rootCount : ℝ) + (G.boundaryCount : ℝ) := by
      rw [V3Grid.initialCount_eq]; push_cast; ring
    rw [e]
    have : (G.rootCount : ℝ) ≤ (G.coarse.card : ℝ) := by exact_mod_cast this
    linarith
  unfold V3Grid.W0
  have hA := p.common.localAllowance_pos
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hA.le) h1

end V3GridSchedule
end SqrtDiffusion.Algorithm

namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3KL
open SqrtDiffusion.Complexity.V3Count MeasureTheory InformationTheory
open scoped ENNReal

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- The exponent `k` of `Λ = 𝔏₂^k`, `V₀ = d⋆ 𝔏₂^k` in Claim `claim:count`: `k = C_{W0} + C_V + C_W + 2`. -/
def kexp : ℕ :=
  V3GridCountSchedule.CW0 T.c + V3GridCountSchedule.CV T.c (virtualFailureExponent (T.S data sched) T.P.cv) + T.c.CW + 2

theorem hk_table : T.c.CL2 + T.c.CW + 1 ≤ T.c.CL2 * kexp T data sched := by
  have h1 := T.c.one_le_CL2
  unfold kexp
  nlinarith [Nat.zero_le (V3GridCountSchedule.CW0 T.c), Nat.zero_le (V3GridCountSchedule.CV T.c (virtualFailureExponent (T.S data sched) T.P.cv)), Nat.zero_le T.c.CW]

/-- `W₀ ≥ 0`. -/
theorem W0_nonneg_table : 0 ≤ (T.G data sched).W0 sched.common.localAllowance := by
  unfold V3Grid.W0
  have := sched.common.localAllowance_pos
  positivity

/-- **`W₀ < W`** for the table. -/
theorem W0_lt_W_table : (T.G data sched).W0 sched.common.localAllowance < (sched.common.W : ℝ) :=
  V3GridSchedule.W0_lt_W sched (T.toEarlyChoice.schedData data sched).retained.1

/-- **`W₀ ≤ n₀ 𝔏₂^k`**. -/
theorem W0_le_Lam_table :
    (T.G data sched).W0 sched.common.localAllowance ≤ sched.n0 * sched.common.L2 ^ kexp T data sched := by
  have h := V3GridCountSchedule.W0_le (T.S data sched)
  have hL2 : 1 ≤ sched.common.L2 := sched.common.one_lt_L2.le
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ sched.n0_pos.le
  have e : V3GridCountSchedule.CW0 (T.S data sched).c = V3GridCountSchedule.CW0 T.c := rfl
  exact pow_le_pow_right₀ hL2 (by unfold kexp; omega)

/-- The rare-mixture constant `C_H`, large enough that `C₁(1 + 1/C_M²) ≤ C_H` (`C_H ≥ 1`). -/
def chOf (C1 CM : ℝ) : ℝ := max 1 (C1 * (1 + 1 / CM ^ 2))

theorem one_le_chOf (C1 CM : ℝ) : 1 ≤ chOf C1 CM := le_max_left _ _

theorem chOf_ge (C1 CM : ℝ) : C1 * (1 + 1 / CM ^ 2) ≤ chOf C1 CM := le_max_right _ _

/-- **The scalar data of `thm:kl` for the table**: `KLScales.ofParameters` with `C_B, 𝗯, C_M` of the table, `W₀ = A_loc · #(initial partition)`, `V₀ = d⋆ 𝔏₂^k`, `Λ = 𝔏₂^k`;
the hypotheses `W₀ < W`, `W₀ ≤ n₀ 𝔏₂^k`, `C_{𝔏₂}+C_W+1 ≤ C_{𝔏₂} k`, `V₀ = d⋆ 𝔏₂^k` are discharged. -/
def klScalesOfTable (epsbar epsSc CH : ℝ) (hεsc : 0 ≤ epsSc) (hεle : epsSc ≤ epsbar) (hCH : 1 ≤ CH)
    (hsmall : CH * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4) : KLScales :=
  KLScales.ofParameters sched epsbar epsSc ((T.G data sched).W0 sched.common.localAllowance)
    (data.dstar * sched.common.L2 ^ kexp T data sched) T.CB CH T.CM T.bexp (kexp T data sched) hεsc hεle
    T.one_le_CB T.one_le_bexp hCH T.CM_pos (W0_nonneg_table T data sched) (W0_lt_W_table T data sched)
    (W0_le_Lam_table T data sched) rfl (hk_table T data sched) hsmall

/-- **`thm:kl` for the table** (`thm_kl_of_parameters` with the table's `C_B, 𝗯, C_M`, `C_H = chOf C₁ C_M`, `W₀`, `V₀ = d⋆𝔏₂^k`, `Λ = 𝔏₂^k`).  Discharged from the table:
`1 ≤ C_B`, `1 ≤ 𝗯`, `0 < C_M`, `1 ≤ C_H`, `C₁(1+1/C_M²) ≤ C_H`, `W₀ ≥ 0`, `W₀ < W`, `W₀ ≤ n₀ 𝔏₂^k`, `V₀ = d⋆ 𝔏₂^k`, `C_{𝔏₂}+C_W+1 ≤ C_{𝔏₂} k`.  Remaining:
the smallness assumption `hsmall` (`C_H(ξ² + B² ε̄²) ≤ 1/4`, a hypothesis of `thm:kl`), `0 ≤ ε_sc ≤ ε̄`, the two inputs `hA` (`prop:hellinger-cap`), `hS` (`prop:auxiliary-kl`), `hκ0`. -/
theorem thm_kl_of_table (epsbar epsSc : ℝ) (hεsc : 0 ≤ epsSc) (hεle : epsSc ≤ epsbar) {C1 : ℝ}
    (hsmall : chOf C1 T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (κ0 : ℝ≥0∞)
    (hκ0 : κ0 ≤ ENNReal.ofReal (data.xi ^ 2))
    {C2 C Caux Ca : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCa : 0 ≤ Ca)
    (A : ℕ → ProbabilityMeasure (Ω × ℕ))
    (hA : HellingerCapStatement π A (klScalesOfTable T data sched epsbar epsSc (chOf C1 T.CM) hεsc hεle
      (one_le_chOf _ _) hsmall) C1 C2)
    (S : ProbabilityMeasure (Ω × ℕ))
    (hS : AuxSamplerStatement π S κ0 (klScalesOfTable T data sched epsbar epsSc (chOf C1 T.CM) hεsc hεle
      (one_le_chOf _ _) hsmall) C Caux Ca
      (klScalesOfTable T data sched epsbar epsSc (chOf C1 T.CM) hεsc hεle (one_le_chOf _ _) hsmall).epsH) :
    type_of% (thm_kl_of_parameters sched epsbar epsSc ((T.G data sched).W0 sched.common.localAllowance)
      (data.dstar * sched.common.L2 ^ kexp T data sched) T.CB (chOf C1 T.CM) T.CM T.bexp (kexp T data sched)
      hεsc hεle T.one_le_CB T.one_le_bexp (one_le_chOf _ _) T.CM_pos (W0_nonneg_table T data sched)
      (W0_lt_W_table T data sched) (W0_le_Lam_table T data sched) rfl (hk_table T data sched) hsmall π κ0 hκ0 hC1
      (chOf_ge C1 T.CM) hC2 hC hCaux hCa A hA S hS) :=
  thm_kl_of_parameters sched epsbar epsSc ((T.G data sched).W0 sched.common.localAllowance)
      (data.dstar * sched.common.L2 ^ kexp T data sched) T.CB (chOf C1 T.CM) T.CM T.bexp (kexp T data sched)
      hεsc hεle T.one_le_CB T.one_le_bexp (one_le_chOf _ _) T.CM_pos (W0_nonneg_table T data sched)
      (W0_lt_W_table T data sched) (W0_le_Lam_table T data sched) rfl (hk_table T data sched) hsmall π κ0 hκ0 hC1
      (chOf_ge C1 T.CM) hC2 hC hCaux hCa A hA S hS

end SqrtDiffusion.Parameters.V3Arith
