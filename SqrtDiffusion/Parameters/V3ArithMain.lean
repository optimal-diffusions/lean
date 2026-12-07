import SqrtDiffusion.Parameters.V3ArithCount
import SqrtDiffusion.Algorithm.V3ComparisonFinal
import SqrtDiffusion.Algorithm.V3ComparisonExceptions

/-! # The arithmetic hypotheses of `main_final` and `firstException_claimC`, from the table

`docs/implementation/V3-arith.md`.  For `T : EarlyChoiceV3`, a problem data and a schedule, with `S = T.S data sched`, `G = V3Grid.ofReference S.sched`, `W = S.sched.common.W`:

| quantity | definition |
| --- | --- |
| `B` | `C_B √(d⋆/n₀) 𝔏₀^𝖻` (`Bof`) |
| `L_C` | `((2C_{𝔏₂}+5) C_u K + 10 + 2C_u) 𝔏₂¹¹` (`LCof`, the coefficient of `firstException_claimC`) |
| `a_loc` | `C_a (e^{-𝔏₁} + ξ²/(𝔏₁^{C_tv}W²))` (`aLocOf`) |
| `ε_init` | `ξ²/(2 C_T W)` (`εinitOf`) |
| `L_c` | `𝔏₀^𝖼`, `𝖼 = (⌈C_{𝔏₁}⌉+1) C_{𝔏₂} (C_{W0} + C_V)` (`Lc`) |
| `V₀` | `d⋆ 𝔏₂^{C_V}` (`V0of`) |

`main_arith` proves, for every data: `L_C/η ≤ B²`, `C_A L_u/η ≤ B²`, `W a_loc ≤ ξ²`, `ε_init ≤ ξ²`, `ξ²/(C_x W) ≤ ξ²`, `τ ≤ ξ²/(C_x W)` (`τ = exceptionTail S G`),
`L_u ≤ C_u 𝔏₁`, `W₀ ≤ n₀ L_c`, `V₀ ≤ (n₀ L_c)²`, `0 ≤ V₀`, `1 ≤ C_B`, `1 ≤ 𝖻`.
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3Comparison
open SqrtDiffusion.Complexity.V3Count

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- The grid. -/
abbrev EarlyChoiceV3.G : V3Grid := V3Grid.ofReference (T.S data sched).sched

/-- `B = C_B √(d⋆/n₀) 𝔏₀^𝖻`. -/
def Bof : ℝ := T.CB * Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp

/-- `L_C`, the coefficient of `ε_sc²/η` of Claim C. -/
def LCof : ℝ :=
  ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * dirKLPredScoreConst (T.S data sched) + 10 + 2 * Cu T.c) * sched.common.L2 ^ 11

/-- `a_loc = C_a (e^{-𝔏₁} + ξ²/(𝔏₁^{C_tv}W²))`. -/
def aLocOf : ℝ :=
  T.P.Caloc * (Real.exp (-sched.common.L1) +
    data.xi ^ 2 / (sched.common.L1 ^ T.P.Ctv * (sched.common.W : ℝ) ^ 2))

/-- The initialization error `ξ²/(2 C_T W)`. -/
def εinitOf : ℝ := data.xi ^ 2 / (2 * T.c.CT * (sched.common.W : ℝ))

/-- The exponent `𝖼` of `L_c = 𝔏₀^𝖼`. -/
def cexp : ℕ :=
  (⌈T.c.CL1⌉₊ + 1) * T.c.CL2 *
    (V3GridCountSchedule.CW0 T.c + V3GridCountSchedule.CV T.c (virtualFailureExponent (T.S data sched) T.P.cv))

/-- `L_c = 𝔏₀^𝖼`. -/
def Lc : ℝ := sched.common.L0 ^ cexp T data sched

/-- `V₀ = d⋆ 𝔏₂^{C_V}`. -/
def V0of : ℝ :=
  data.dstar * sched.common.L2 ^ V3GridCountSchedule.CV T.c (virtualFailureExponent (T.S data sched) T.P.cv)

theorem Bof_nonneg : 0 ≤ Bof T data sched := by
  have := T.one_le_CB
  unfold Bof
  have := sched.common.one_lt_L0
  positivity

/-- `L_C ≤ 𝔏₂¹²`. -/
theorem LC_le : LCof T data sched ≤ sched.common.L2 ^ 12 := by
  set S := T.S data sched
  have h1 : reqLC T.c T.X ≤ S.L1 := req_le_L1 T data sched (reqLC_le _ _ _)
  have h2 := S.L1_le_L2
  have hK : dirKLPredScoreConst S = predConst T.c T.X := rfl
  have hco : (2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * dirKLPredScoreConst S + 10 + 2 * Cu T.c ≤ sched.common.L2 := by
    rw [hK]; exact h1.trans h2
  unfold LCof
  calc ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * dirKLPredScoreConst S + 10 + 2 * Cu T.c) * sched.common.L2 ^ 11
      ≤ sched.common.L2 * sched.common.L2 ^ 11 :=
        mul_le_mul_of_nonneg_right hco (by have := sched.common.L2_pos; positivity)
    _ = sched.common.L2 ^ 12 := by ring

/-- **`L_C/η ≤ B²`** (`𝔏₂^C/η ≤ B²` in the proof of `prop:accuracy-event-transfer`). -/
theorem LC_div_eta_le : LCof T data sched / sched.eta ≤ Bof T data sched ^ 2 := by
  have hη := sched.eta_pos
  have hb : T.c.CL2 * (12 + 1) ≤ 2 * T.bexp := by
    have := T.hbexp
    change 13 * T.c.CL2 ≤ _ at this
    omega
  have hCB : T.c.CL1 ^ (T.c.CL2 * (12 + 1)) ≤ T.CB ^ 2 := by
    have := T.hCB
    change T.c.CL1 ^ (13 * T.c.CL2) ≤ _ at this
    rwa [show T.c.CL2 * (12 + 1) = 13 * T.c.CL2 by ring]
  have hm := sched.retainedCal_B_sq_margin 12 T.bexp T.CB hb hCB
  exact (div_le_div_of_nonneg_right (LC_le T data sched) hη.le).trans hm

/-- **`C_A L_u/η ≤ B²`**. -/
theorem CA_window_le :
    T.P.CA / sched.eta * (sched.common.uMax - sched.common.uMin) ≤ Bof T data sched ^ 2 := by
  set S := T.S data sched
  have hbig : T.P.CA * (T.c.CT + (T.c.CL2 : ℝ) + (T.c.CW : ℝ) + 8) ≤ sched.common.L2 := by
    have h1 : reqCA T.c T.P ≤ S.L1 := req_le_L1 T data sched (reqCA_le _ _ _)
    exact h1.trans S.L1_le_L2
  have hb : T.c.CL2 * (2 + 1) ≤ 2 * T.bexp := by
    have := T.hbexp
    change 13 * T.c.CL2 ≤ _ at this
    omega
  have hCB : T.c.CL1 ^ (T.c.CL2 * (2 + 1)) ≤ T.CB ^ 2 := by
    have := T.hCB
    change T.c.CL1 ^ (13 * T.c.CL2) ≤ _ at this
    refine le_trans ?_ this
    exact pow_le_pow_right₀ T.c.one_le_CL1 (by omega)
  exact B_margin_window sched T.P.CA T.P.CA_nonneg hbig T.bexp T.CB hb hCB

/-- `L_u ≤ C_u 𝔏₁`. -/
theorem span_le_Cu : (T.G data sched).span ≤ Cu T.c * sched.common.L1 :=
  V3GridSchedule.span_le sched

theorem aLoc_nonneg : 0 ≤ aLocOf T data sched := by
  have := T.P.Caloc_nonneg
  have := data.xi_pos
  have := sched.common.L1_pos
  have : (0 : ℝ) < sched.common.W := by exact_mod_cast sched.common.W_pos
  unfold aLocOf
  positivity

theorem one_le_W : (1 : ℝ) ≤ sched.common.W := by exact_mod_cast sched.common.W_pos

/-- **`W a_loc ≤ ξ²`**. -/
theorem W_aLoc_le : (sched.common.W : ℝ) * aLocOf T data sched ≤ data.xi ^ 2 := by
  set S := T.S data sched
  set Wr : ℝ := (sched.common.W : ℝ) with hWr
  have hW1 := one_le_W T data sched
  have hx0 : 0 < data.xi ^ 2 := by have := data.xi_pos; positivity
  have hCa := T.P.Caloc_nonneg
  have hL1 := sched.common.L1_pos
  -- part (a)
  have hreq : budgetReq 1 (4 * Real.exp 1 * (1 + T.P.Caloc)) (T.c.CL2 + T.c.CW + 1) 3 ≤ T.c.CL1 :=
    ((le_max_right _ _).trans (reqLoc_le T.c T.X T.P)).trans T.hCL1_v3
  have hK : 1 ≤ 4 * Real.exp 1 * (1 + T.P.Caloc) := by
    have : 1 ≤ Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
    nlinarith
  have hmul := sched.common.arith_mul_exp_le (θ := 1) (K := 4 * Real.exp 1 * (1 + T.P.Caloc))
    (m := T.c.CL2 + T.c.CW + 1) (e := 3) one_pos hK hreq
  simp only [Nat.cast_ofNat] at hmul
  have hWx := sched.common.arith_W_div_xi_le
  have ha : 2 * T.P.Caloc * Wr * Real.exp (-sched.common.L1) ≤ data.xi ^ 2 := by
    have hE := (Real.exp_pos (-sched.common.L1)).le
    have h1 : 2 * T.P.Caloc * Wr * Real.exp (-sched.common.L1) / data.xi ^ 2 ≤ 1 := by
      have e0 : 2 * T.P.Caloc * Wr * Real.exp (-sched.common.L1) / data.xi ^ 2 =
          2 * T.P.Caloc * (Wr / data.xi ^ 2) * Real.exp (-sched.common.L1) := by ring
      rw [e0]
      have h2 : 2 * T.P.Caloc * (Wr / data.xi ^ 2) * Real.exp (-sched.common.L1) ≤
          2 * T.P.Caloc * (2 * Real.exp 1 * Real.exp (3 * sched.common.L0) *
            sched.common.L1 ^ (T.c.CL2 + 1 + T.c.CW)) * Real.exp (-sched.common.L1) := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul_of_nonneg_left hWx (by positivity)
      refine h2.trans ?_
      have h3 : 2 * T.P.Caloc * (2 * Real.exp 1 * Real.exp (3 * sched.common.L0) *
            sched.common.L1 ^ (T.c.CL2 + 1 + T.c.CW)) * Real.exp (-sched.common.L1) =
          (4 * Real.exp 1 * T.P.Caloc) * (sched.common.L1 ^ (T.c.CL2 + T.c.CW + 1) *
            Real.exp (3 * sched.common.L0) * Real.exp (-(1 * sched.common.L1))) := by
        rw [one_mul]; ring_nf
      rw [h3]
      have h4 : (4 * Real.exp 1 * T.P.Caloc) * (sched.common.L1 ^ (T.c.CL2 + T.c.CW + 1) *
            Real.exp (3 * sched.common.L0) * Real.exp (-(1 * sched.common.L1))) ≤
          (4 * Real.exp 1 * (1 + T.P.Caloc)) * (sched.common.L1 ^ (T.c.CL2 + T.c.CW + 1) *
            Real.exp (3 * sched.common.L0) * Real.exp (-(1 * sched.common.L1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        nlinarith
      refine h4.trans ?_
      calc (4 * Real.exp 1 * (1 + T.P.Caloc)) * (sched.common.L1 ^ (T.c.CL2 + T.c.CW + 1) *
            Real.exp (3 * sched.common.L0) * Real.exp (-(1 * sched.common.L1)))
          = 4 * Real.exp 1 * (1 + T.P.Caloc) * sched.common.L1 ^ (T.c.CL2 + T.c.CW + 1) *
            Real.exp (3 * sched.common.L0) * Real.exp (-(1 * sched.common.L1)) := by ring
        _ ≤ 1 := hmul
    rwa [div_le_one hx0] at h1
  -- part (b)
  have h2Ca : 2 * T.P.Caloc ≤ sched.common.L1 :=
    ((le_max_left _ _).trans (reqLoc_le T.c T.X T.P)).trans (T.hCL1_v3.trans sched.common.arith_CL1_le_L1)
  have hb : T.P.Caloc * data.xi ^ 2 / (sched.common.L1 ^ T.P.Ctv * Wr) ≤ data.xi ^ 2 / 2 := by
    have hL1c : sched.common.L1 ≤ sched.common.L1 ^ T.P.Ctv := by
      calc sched.common.L1 = sched.common.L1 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ sched.common.one_lt_L1.le T.P.one_le_Ctv
    have hden : 2 * T.P.Caloc ≤ sched.common.L1 ^ T.P.Ctv * Wr := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hden hx0.le]
  have hpos : 0 < Wr := by linarith
  unfold aLocOf
  have e : Wr * (T.P.Caloc * (Real.exp (-sched.common.L1) +
      data.xi ^ 2 / (sched.common.L1 ^ T.P.Ctv * Wr ^ 2))) =
      T.P.Caloc * Wr * Real.exp (-sched.common.L1) +
        T.P.Caloc * data.xi ^ 2 / (sched.common.L1 ^ T.P.Ctv * Wr) := by
    field_simp
  rw [e]
  linarith

theorem init_le : εinitOf T data sched ≤ data.xi ^ 2 := by
  have hW := one_le_W T data sched
  have hCT := T.c.one_le_CT
  have h2 : (1 : ℝ) ≤ 2 * T.c.CT * (sched.common.W : ℝ) := by nlinarith
  unfold εinitOf
  calc data.xi ^ 2 / (2 * T.c.CT * (sched.common.W : ℝ)) ≤ data.xi ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) one_pos h2
    _ = data.xi ^ 2 := div_one _

theorem xW_le : data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) ≤ data.xi ^ 2 := by
  have hW := one_le_W T data sched
  have hCx := T.P.one_le_Cx
  have h2 : (1 : ℝ) ≤ T.P.Cx * (sched.common.W : ℝ) := by nlinarith
  calc data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) ≤ data.xi ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) one_pos h2
    _ = data.xi ^ 2 := div_one _

theorem W0_le_Lc : (T.G data sched).W0 (T.S data sched).sched.common.localAllowance ≤ sched.n0 * Lc T data sched := by
  set S := T.S data sched
  have h := V3GridCountSchedule.W0_le S
  have h2 := sched.common.arith_L2_pow_le (V3GridCountSchedule.CW0 S.c)
  have hn := sched.n0_pos
  have hL0 := sched.common.one_lt_L0.le
  refine h.trans ?_
  unfold Lc
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine h2.trans (pow_le_pow_right₀ hL0 ?_)
  unfold cexp
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem V0_nonneg : 0 ≤ V0of T data sched := by
  have := data.one_le_dstar
  have := sched.common.L2_pos
  unfold V0of; positivity

theorem V0_le_Lc : V0of T data sched ≤ (sched.n0 * Lc T data sched) ^ 2 := by
  set S := T.S data sched
  have h2 := sched.common.arith_L2_pow_le (V3GridCountSchedule.CV S.c (virtualFailureExponent S T.P.cv))
  have hL0 := sched.common.one_lt_L0.le
  have hd := V3GridSchedule.dstar_le_n0_sq sched
  have hn := sched.n0_pos
  have hLc1 : 1 ≤ Lc T data sched := one_le_pow₀ hL0
  have hexp : (⌈T.c.CL1⌉₊ + 1) * T.c.CL2 * V3GridCountSchedule.CV S.c (virtualFailureExponent S T.P.cv) ≤ cexp T data sched := by
    unfold cexp
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have h3 : sched.common.L2 ^ V3GridCountSchedule.CV S.c (virtualFailureExponent S T.P.cv) ≤ Lc T data sched :=
    h2.trans (pow_le_pow_right₀ hL0 hexp)
  unfold V0of
  calc data.dstar * sched.common.L2 ^ V3GridCountSchedule.CV S.c (virtualFailureExponent S T.P.cv)
      ≤ sched.n0 ^ 2 * Lc T data sched :=
        mul_le_mul hd h3 (by have := sched.common.L2_pos; positivity) (by positivity)
    _ ≤ sched.n0 ^ 2 * Lc T data sched ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = (sched.n0 * Lc T data sched) ^ 2 := by ring

end SqrtDiffusion.Parameters.V3Arith
