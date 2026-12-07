import SqrtDiffusion.Parameters.V3ArithMain

/-! # The tail bound `τ ≤ ξ²/(C_x W)` of Claim C, from the table

`docs/implementation/V3-arith.md`.  `tail_bound`: `exceptionTail S G ≤ K_τ 𝔏₂⁷ 𝔡₂ e^{-c_*𝔏₁}` with the absolute constant `K_τ = tailConst`
(`D ≤ (2C_{𝔏₂}+5)𝔏₁`, `L_u ≤ C_u 𝔏₁`, `1/h_f = 𝔏₂⁴𝔡₂`, `coarseTail ≤ 4513 C₀⁴ 𝔏₂ e^{-c_*𝔏₁}`, `N_b ≤ 4𝔡₂ + L_u 𝔏₂⁴ 𝔡₂ + 1`);
`tail_le`: `exceptionTail S G ≤ ξ²/(C_x W)` once `C_{𝔏₁}` is large (`reqTail`).
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3Comparison

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

theorem rate_pos : 0 < rate T.X :=
  lt_min (by norm_num) (Real.log_pos T.X.κp_gt)

theorem rate_le_one : rate T.X ≤ 1 := (min_le_left _ _).trans (by norm_num)

theorem rate_eq : dirKLMsRate (T.S data sched) = rate T.X := rfl

/-- `coarseTail ≤ 4513 C₀⁴ 𝔏₂ e^{-c_*𝔏₁}`. -/
theorem coarseTail_le :
    coarseTail (T.S data sched) ≤
      4513 * T.c.C0 ^ 4 * sched.common.L2 * Real.exp (-(rate T.X * sched.common.L1)) := by
  set S := T.S data sched
  have hr := rate_le_one T
  have hr0 := rate_pos T
  have hL1 := S.L1_pos
  have hE : Real.exp (-S.L1) ≤ Real.exp (-(rate T.X * S.L1)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE0 := (Real.exp_pos (-(rate T.X * S.L1))).le
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have hC0 : 1 ≤ T.c.C0 := T.c.one_le_C0
  have hc1 : 1 ≤ T.c.C0 ^ 4 := one_le_pow₀ hC0
  have hu : 1 ≤ T.c.C0 ^ 4 * S.L2 := by nlinarith
  have hcoef : 1 + (280 * T.c.C0 ^ 4 + 16 * (264 * T.c.C0 ^ 4 * S.L2) + 8) ≤ 4513 * (T.c.C0 ^ 4 * S.L2) := by
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ T.c.C0 ^ 4)]
  unfold coarseTail
  rw [show dirKLMsRate S = rate T.X from rfl]
  calc Real.exp (-S.L1) + (280 * T.c.C0 ^ 4 + 16 * (264 * T.c.C0 ^ 4 * S.L2) + 8) * Real.exp (-(rate T.X * S.L1))
      ≤ 1 * Real.exp (-(rate T.X * S.L1)) +
        (280 * T.c.C0 ^ 4 + 16 * (264 * T.c.C0 ^ 4 * S.L2) + 8) * Real.exp (-(rate T.X * S.L1)) := by
        rw [one_mul]; linarith
    _ = (1 + (280 * T.c.C0 ^ 4 + 16 * (264 * T.c.C0 ^ 4 * S.L2) + 8)) * Real.exp (-(rate T.X * S.L1)) := by ring
    _ ≤ (4513 * (T.c.C0 ^ 4 * S.L2)) * Real.exp (-(rate T.X * S.L1)) :=
        mul_le_mul_of_nonneg_right hcoef hE0
    _ = 4513 * T.c.C0 ^ 4 * S.L2 * Real.exp (-(rate T.X * S.L1)) := by ring

/-- **`τ ≤ K_τ 𝔏₂⁷ 𝔡₂ e^{-c_*𝔏₁}`**. -/
theorem tail_bound :
    exceptionTail (T.S data sched) (T.G data sched) ≤
      tailConst T.c * sched.common.L2 ^ 7 * sched.common.d2 * Real.exp (-(rate T.X * sched.common.L1)) := by
  set S := T.S data sched with hS
  set G := T.G data sched with hG
  set E : ℝ := Real.exp (-(rate T.X * S.L1)) with hEdef
  have hr := rate_le_one T
  have hL1 := S.L1_pos
  have hL1' : 1 ≤ S.L1 := S.one_lt_L1.le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : Real.exp (-S.L1) ≤ E := Real.exp_le_exp.2 (by nlinarith)
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have hL12 := S.L1_le_L2
  have hd1 : 1 ≤ S.d2 := S.sched.common.one_lt_d2.le
  have hd0 := S.d2_pos
  have hC0 : 1 ≤ T.c.C0 := T.c.one_le_C0
  have hCu : 0 ≤ Cu T.c := by have := T.c.one_le_CT; unfold Cu; positivity
  have hD := fineDepth_le S G rfl rfl
  have hN := boundaryCount_le S G rfl rfl
  have hspan : G.span ≤ Cu T.c * S.L1 := span_le_Cu T data sched
  have hspan0 := G.span_pos
  have hct := coarseTail_le T data sched
  have hct0 : 0 ≤ coarseTail S := by
    have := coarseTail_nonneg S; exact this
  have hF : G.hF = 1 / (S.L2 ^ 4 * S.d2) := rfl
  have hF' : 1 / G.hF = S.L2 ^ 4 * S.d2 := by rw [hF, one_div_one_div]
  have hspF : G.span / G.hF = G.span * (S.L2 ^ 4 * S.d2) := by rw [div_eq_mul_one_div, hF']
  have hLL : S.L1 * S.L1 ≤ S.L2 ^ 2 := by nlinarith
  have hL25 : 1 ≤ S.L2 ^ 5 := one_le_pow₀ hL2
  have hL27 : S.L2 ^ 5 ≤ S.L2 ^ 7 := pow_le_pow_right₀ hL2 (by norm_num)
  -- the coarse part
  have h1 : (G.fineDepth : ℝ) * (G.span / G.hF * coarseTail S) ≤
      ((2 * (T.c.CL2 : ℝ) + 5) * S.L1) * ((Cu T.c * S.L1 * (S.L2 ^ 4 * S.d2)) *
        (4513 * T.c.C0 ^ 4 * S.L2 * E)) := by
    rw [hspF]
    have a1 : G.span * (S.L2 ^ 4 * S.d2) ≤ (Cu T.c * S.L1) * (S.L2 ^ 4 * S.d2) :=
      mul_le_mul_of_nonneg_right hspan (by positivity)
    have a2 : G.span * (S.L2 ^ 4 * S.d2) * coarseTail S ≤
        ((Cu T.c * S.L1) * (S.L2 ^ 4 * S.d2)) * (4513 * T.c.C0 ^ 4 * S.L2 * E) :=
      mul_le_mul a1 hct hct0 (by positivity)
    exact mul_le_mul hD a2 (by positivity) (by positivity)
  have h1' : ((2 * (T.c.CL2 : ℝ) + 5) * S.L1) * ((Cu T.c * S.L1 * (S.L2 ^ 4 * S.d2)) *
        (4513 * T.c.C0 ^ 4 * S.L2 * E)) ≤
      ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4)) * S.L2 ^ 7 * S.d2 * E := by
    have hK : 0 ≤ (2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4) := by positivity
    calc ((2 * (T.c.CL2 : ℝ) + 5) * S.L1) * ((Cu T.c * S.L1 * (S.L2 ^ 4 * S.d2)) *
          (4513 * T.c.C0 ^ 4 * S.L2 * E))
        = ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4)) * (S.L1 * S.L1) * (S.L2 ^ 5 * S.d2 * E) := by ring
      _ ≤ ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4)) * S.L2 ^ 2 * (S.L2 ^ 5 * S.d2 * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hK) (by positivity)
      _ = ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4)) * S.L2 ^ 7 * S.d2 * E := by ring
  -- the boundary part
  have hNb : (G.boundaryCount : ℝ) ≤ (5 + Cu T.c) * S.L2 ^ 5 * S.d2 := by
    have a1 : G.span * S.L2 ^ 4 * S.d2 ≤ (Cu T.c * S.L1) * S.L2 ^ 4 * S.d2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspan (by positivity)) hd0.le
    have a2 : (Cu T.c * S.L1) * S.L2 ^ 4 * S.d2 ≤ Cu T.c * S.L2 ^ 5 * S.d2 := by
      have : Cu T.c * S.L1 ≤ Cu T.c * S.L2 := mul_le_mul_of_nonneg_left hL12 hCu
      calc (Cu T.c * S.L1) * S.L2 ^ 4 * S.d2 ≤ (Cu T.c * S.L2) * S.L2 ^ 4 * S.d2 := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hd0.le
        _ = Cu T.c * S.L2 ^ 5 * S.d2 := by ring
    have a3 : 5 * S.d2 ≤ 5 * S.L2 ^ 5 * S.d2 := by nlinarith
    have a4 : 5 * S.L2 ^ 5 * S.d2 + Cu T.c * S.L2 ^ 5 * S.d2 = (5 + Cu T.c) * S.L2 ^ 5 * S.d2 := by ring
    linarith
  have h2 : (G.boundaryCount : ℝ) * Real.exp (-S.L1) ≤ (5 + Cu T.c) * S.L2 ^ 7 * S.d2 * E := by
    have hB0 : 0 ≤ (5 + Cu T.c) * S.L2 ^ 5 * S.d2 := by positivity
    calc (G.boundaryCount : ℝ) * Real.exp (-S.L1) ≤ ((5 + Cu T.c) * S.L2 ^ 5 * S.d2) * E :=
          mul_le_mul hNb hE1 (Real.exp_pos _).le hB0
      _ ≤ ((5 + Cu T.c) * S.L2 ^ 7 * S.d2) * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          have : (5 + Cu T.c) * S.L2 ^ 5 ≤ (5 + Cu T.c) * S.L2 ^ 7 :=
            mul_le_mul_of_nonneg_left hL27 (by positivity)
          exact mul_le_mul_of_nonneg_right this hd0.le
  show exceptionTail S G ≤ tailConst T.c * S.L2 ^ 7 * S.d2 * E
  unfold exceptionTail tailConst
  have hfin : ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4)) * S.L2 ^ 7 * S.d2 * E +
      (5 + Cu T.c) * S.L2 ^ 7 * S.d2 * E =
      ((2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4) + 5 + Cu T.c) * S.L2 ^ 7 * S.d2 * E := by ring
  linarith

theorem tailConst_ge_one : 1 ≤ tailConst T.c := by
  have hCu : 0 ≤ Cu T.c := by have := T.c.one_le_CT; unfold Cu; positivity
  have : 0 ≤ (2 * (T.c.CL2 : ℝ) + 5) * Cu T.c * (4513 * T.c.C0 ^ 4) := by positivity
  unfold tailConst
  linarith

/-- **`τ ≤ ξ²/(C_x W)`** (`firstException_claimC`'s tail hypothesis), once `C_{𝔏₁}` is large. -/
theorem tail_le :
    exceptionTail (T.S data sched) (T.G data sched) ≤ data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) := by
  set S := T.S data sched with hS
  have hW1 := one_le_W T data sched
  have hx0 : 0 < data.xi ^ 2 := by have := data.xi_pos; positivity
  have hCx := T.P.one_le_Cx
  rw [le_div_iff₀ (by positivity)]
  have hb := tail_bound T data sched
  have hreq : budgetReq (rate T.X) (2 * T.P.Cx * tailConst T.c * Real.exp 2) (T.c.CW + 9 * T.c.CL2 + 2) 4 ≤ T.c.CL1 :=
    (reqTail_le T.c T.X T.P).trans T.hCL1_v3
  have hK : 1 ≤ 2 * T.P.Cx * tailConst T.c * Real.exp 2 := by
    have h1 := tailConst_ge_one T
    have h2 : 1 ≤ Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
    have h3 : 1 ≤ T.P.Cx * tailConst T.c := by nlinarith
    nlinarith
  have hmul := sched.common.arith_mul_exp_le (θ := rate T.X) (K := 2 * T.P.Cx * tailConst T.c * Real.exp 2)
    (m := T.c.CW + 9 * T.c.CL2 + 2) (e := 4) (rate_pos T) hK hreq
  simp only [Nat.cast_ofNat] at hmul
  have hWd := sched.common.arith_W_d2_div_xi_le
  replace hWd := (div_le_iff₀ hx0).1 hWd
  have hL2 : sched.common.L2 = sched.common.L1 ^ T.c.CL2 := rfl
  have hCL2 : sched.common.constants.CL2 = T.c.CL2 := rfl
  have hCW : sched.common.constants.CW = T.c.CW := rfl
  simp only [hCL2, hCW] at hWd
  have hE0 := (Real.exp_pos (-(rate T.X * sched.common.L1))).le
  have hKt : 0 ≤ tailConst T.c := by have := tailConst_ge_one T; linarith
  set E : ℝ := Real.exp (-(rate T.X * sched.common.L1)) with hE
  have hL27 : 0 ≤ sched.common.L2 ^ 7 := by have := S.L2_pos; positivity
  calc exceptionTail S (T.G data sched) * (T.P.Cx * (sched.common.W : ℝ))
      ≤ (tailConst T.c * sched.common.L2 ^ 7 * sched.common.d2 * E) * (T.P.Cx * (sched.common.W : ℝ)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (T.P.Cx * tailConst T.c * sched.common.L2 ^ 7 * E) * ((sched.common.W : ℝ) * sched.common.d2) := by ring
    _ ≤ (T.P.Cx * tailConst T.c * sched.common.L2 ^ 7 * E) *
          (2 * Real.exp 2 * Real.exp (4 * sched.common.L0) * sched.common.L1 ^ (2 * T.c.CL2 + 2 + T.c.CW) * data.xi ^ 2) :=
        mul_le_mul_of_nonneg_left hWd (by positivity)
    _ = data.xi ^ 2 * (2 * T.P.Cx * tailConst T.c * Real.exp 2 * sched.common.L1 ^ (T.c.CW + 9 * T.c.CL2 + 2) *
          Real.exp (4 * sched.common.L0) * E) := by
        rw [hL2, ← pow_mul]
        ring
    _ ≤ data.xi ^ 2 * 1 := mul_le_mul_of_nonneg_left hmul hx0.le
    _ = data.xi ^ 2 := mul_one _

end SqrtDiffusion.Parameters.V3Arith
