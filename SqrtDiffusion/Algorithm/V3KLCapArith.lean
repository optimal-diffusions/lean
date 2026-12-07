import SqrtDiffusion.Parameters.V3Arith

/-! # The local Hellinger sum at scale `ξ²/W`: `W² a_loc ≲ ξ²` from the table
(`top_down_proof.tex`, Section 8.2, "`ε₂ ≲ ξ²/W + B²ε_sc²`"; Section 4.4, the choice of the constants)

`docs/implementation/V3-kl-cap.md`.

`V3Arith.W_aLoc_le` (existing) gives `W a_loc ≤ ξ²`, which suffices for `thm:main`.  `prop:hellinger-cap` needs the
document's `W a_loc ≤ ξ²/(CW)`, i.e. `W² a_loc ≲ ξ²`.  With `a_loc = C_a (e^{-𝔏₁} + ξ²/(𝔏₁^{C_tv}W²))` the second term is
`C_a ξ²/𝔏₁^{C_tv} ≤ C_a ξ²`; for the first, `W²/ξ² ≤ 4e² e^{4𝔏₀} 𝔏₁^{2C_{𝔏₂}+2+2C_W}`
(`arith_W_lt`, `arith_W_d2_div_xi_le`), and `K 𝔏₁^m e^{4𝔏₀} e^{-𝔏₁} ≤ 1` for `K = 4e(1+C_a)`,
`m = 2C_{𝔏₂}+2+2C_W` follows from the lower bounds `reqLoc` (the factor `K`) and `reqTail` (the exponent, with
`c_* ≤ 1/16`) on `C_{𝔏₁}` already in the table (`v3CL1Min`).
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

theorem rate_le_sixteenth : rate T.X ≤ 1 / 16 := min_le_left _ _

/-- **`W² a_loc ≤ (e + C_a) ξ²`.** -/
theorem W_sq_aLoc_le :
    (sched.common.W : ℝ) ^ 2 * aLocOf T data sched ≤ (Real.exp 1 + T.P.Caloc) * data.xi ^ 2 := by
  set Wr : ℝ := (sched.common.W : ℝ) with hWr
  have hW1 : (1 : ℝ) ≤ Wr := one_le_W T data sched
  have hWpos : 0 < Wr := by linarith
  have hx0 : 0 < data.xi ^ 2 := by have := data.xi_pos; positivity
  have hCa := T.P.Caloc_nonneg
  have hL1 := sched.common.L1_pos
  have hL1one := sched.common.one_lt_L1
  have he1 : 1 ≤ Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  -- the budget `K 𝔏₁^m e^{4𝔏₀} e^{-𝔏₁} ≤ 1`
  set K : ℝ := 4 * Real.exp 1 * (1 + T.P.Caloc) with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  set m : ℕ := 2 * T.c.CL2 + 2 + 2 * T.c.CW with hm
  have hLoc : reqLoc T.c T.P ≤ T.c.CL1 := (reqLoc_le T.c T.X T.P).trans T.hCL1_v3
  have hTail : budgetReq (rate T.X) (2 * T.P.Cx * tailConst T.c * Real.exp 2) (T.c.CW + 9 * T.c.CL2 + 2) 4 ≤
      T.c.CL1 := (reqTail_le T.c T.X T.P).trans T.hCL1_v3
  have hr0 := rate_pos T
  have hr1 := rate_le_sixteenth T
  have hlogK : 3 * Real.log K ≤ T.c.CL1 := by
    have h1 : budgetReq 1 K (T.c.CL2 + T.c.CW + 1) 3 ≤ T.c.CL1 :=
      (le_max_right _ _).trans hLoc
    have h2 : 3 * Real.log K / 1 ≤ budgetReq 1 K (T.c.CL2 + T.c.CW + 1) 3 :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [div_one] at h2
    exact h2.trans h1
  have h16 : 4 * ((4 : ℕ) : ℝ) / 1 ≤ T.c.CL1 := by
    have h1 : 4 * ((4 : ℕ) : ℝ) / rate T.X ≤ T.c.CL1 := (le_max_left _ _).trans hTail
    have h2 : 4 * ((4 : ℕ) : ℝ) / 1 ≤ 4 * ((4 : ℕ) : ℝ) / rate T.X := by
      apply div_le_div_of_nonneg_left (by positivity) hr0
      linarith
    exact h2.trans h1
  have hm6 : (6 * (m : ℝ) / 1) ^ 2 ≤ T.c.CL1 := by
    have h1 : (6 * ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ) / rate T.X) ^ 2 ≤ T.c.CL1 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hTail)
    refine le_trans ?_ h1
    have h3 : 6 * (m : ℝ) / 1 ≤ 6 * ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ) / rate T.X := by
      rw [div_one, le_div_iff₀ hr0]
      have hmle : (m : ℝ) * rate T.X ≤ ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ) := by
        have hm' : (m : ℝ) ≤ 16 * ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ) := by
          rw [hm]; push_cast; nlinarith [(Nat.cast_nonneg T.c.CW : (0 : ℝ) ≤ T.c.CW),
            (Nat.cast_nonneg T.c.CL2 : (0 : ℝ) ≤ T.c.CL2)]
        have hn0 : (0 : ℝ) ≤ ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (m : ℝ) * rate T.X ≤ (16 * ((T.c.CW + 9 * T.c.CL2 + 2 : ℕ) : ℝ)) * (1 / 16) :=
              mul_le_mul hm' hr1 hr0.le (by positivity)
          _ = _ := by ring
      nlinarith
    exact pow_le_pow_left₀ (by positivity) h3 2
  have hbud : max (4 * ((4 : ℕ) : ℝ) / 1) (max (3 * Real.log K / 1) ((6 * (m : ℝ) / 1) ^ 2)) ≤
      sched.common.constants.CL1 := by
    refine max_le h16 (max_le ?_ hm6)
    rw [div_one]; exact hlogK
  have hmul := sched.common.arith_mul_exp_le (θ := 1) (K := K) (m := m) (e := 4) one_pos hK1 hbud
  simp only [Nat.cast_ofNat, one_mul] at hmul
  -- `W²/ξ² ≤ 4e² e^{4𝔏₀} 𝔏₁^m`
  have hWlt := sched.common.arith_W_lt
  have hWd : Wr * sched.common.d2 / data.xi ^ 2 ≤ 2 * Real.exp 2 * Real.exp (4 * sched.common.L0) *
      sched.common.L1 ^ (2 * T.c.CL2 + 2 + T.c.CW) := sched.common.arith_W_d2_div_xi_le
  have hd2 := sched.common.d2_pos
  have hsq : Wr ^ 2 ≤ data.xi ^ 2 * (4 * Real.exp 2 * Real.exp (4 * sched.common.L0) * sched.common.L1 ^ m) := by
    have h1 : Wr ^ 2 ≤ 2 * sched.common.L1 ^ T.c.CW * (Wr * sched.common.d2) := by
      have := mul_le_mul_of_nonneg_left hWlt.le hWpos.le
      calc Wr ^ 2 = Wr * Wr := by ring
        _ ≤ Wr * (2 * (sched.common.d2 * sched.common.L1 ^ T.c.CW)) := this
        _ = _ := by ring
    have h2 : Wr * sched.common.d2 ≤ data.xi ^ 2 * (2 * Real.exp 2 * Real.exp (4 * sched.common.L0) *
        sched.common.L1 ^ (2 * T.c.CL2 + 2 + T.c.CW)) := by
      rw [div_le_iff₀ hx0] at hWd
      linarith
    calc Wr ^ 2 ≤ 2 * sched.common.L1 ^ T.c.CW * (Wr * sched.common.d2) := h1
      _ ≤ 2 * sched.common.L1 ^ T.c.CW * (data.xi ^ 2 * (2 * Real.exp 2 * Real.exp (4 * sched.common.L0) *
          sched.common.L1 ^ (2 * T.c.CL2 + 2 + T.c.CW))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = data.xi ^ 2 * (4 * Real.exp 2 * Real.exp (4 * sched.common.L0) * sched.common.L1 ^ m) := by
          rw [hm]; ring
  -- `a_loc`
  have hE := (Real.exp_pos (-sched.common.L1)).le
  have hLct : (1 : ℝ) ≤ sched.common.L1 ^ T.P.Ctv := one_le_pow₀ hL1one.le
  have e0 : Wr ^ 2 * aLocOf T data sched =
      T.P.Caloc * Wr ^ 2 * Real.exp (-sched.common.L1) +
        T.P.Caloc * data.xi ^ 2 / sched.common.L1 ^ T.P.Ctv := by
    unfold aLocOf
    rw [← hWr]
    field_simp
  rw [e0]
  have hb : T.P.Caloc * data.xi ^ 2 / sched.common.L1 ^ T.P.Ctv ≤ T.P.Caloc * data.xi ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hCa hx0.le]
  have ha : T.P.Caloc * Wr ^ 2 * Real.exp (-sched.common.L1) ≤ Real.exp 1 * data.xi ^ 2 := by
    have h1 : T.P.Caloc * Wr ^ 2 * Real.exp (-sched.common.L1) ≤
        T.P.Caloc * (data.xi ^ 2 * (4 * Real.exp 2 * Real.exp (4 * sched.common.L0) *
          sched.common.L1 ^ m)) * Real.exp (-sched.common.L1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCa) hE
    refine h1.trans ?_
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 : 4 * Real.exp 1 * T.P.Caloc ≤ K := by rw [hK]; nlinarith [Real.exp_pos 1]
    have h5 : K * sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) * Real.exp (-sched.common.L1) ≤ 1 := hmul
    have h6 : (4 * Real.exp 1 * T.P.Caloc) * sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) *
        Real.exp (-sched.common.L1) ≤ 1 := by
      refine le_trans ?_ h5
      have hpos : 0 ≤ sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) * Real.exp (-sched.common.L1) := by
        positivity
      calc (4 * Real.exp 1 * T.P.Caloc) * sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) *
            Real.exp (-sched.common.L1)
          = (4 * Real.exp 1 * T.P.Caloc) * (sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) *
            Real.exp (-sched.common.L1)) := by ring
        _ ≤ K * (sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) * Real.exp (-sched.common.L1)) :=
            mul_le_mul_of_nonneg_right h4 hpos
        _ = K * sched.common.L1 ^ m * Real.exp (4 * sched.common.L0) * Real.exp (-sched.common.L1) := by ring
    calc T.P.Caloc * (data.xi ^ 2 * (4 * Real.exp 2 * Real.exp (4 * sched.common.L0) *
          sched.common.L1 ^ m)) * Real.exp (-sched.common.L1)
        = Real.exp 1 * data.xi ^ 2 * ((4 * Real.exp 1 * T.P.Caloc) * sched.common.L1 ^ m *
          Real.exp (4 * sched.common.L0) * Real.exp (-sched.common.L1)) := by rw [e2]; ring
      _ ≤ Real.exp 1 * data.xi ^ 2 * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  nlinarith

/-- **`W a_loc ≤ (e + C_a) ξ²/W`**. -/
theorem W_aLoc_le_div :
    (sched.common.W : ℝ) * aLocOf T data sched ≤
      (Real.exp 1 + T.P.Caloc) * (data.xi ^ 2 / (sched.common.W : ℝ)) := by
  have hW := one_le_W T data sched
  have hWpos : (0 : ℝ) < sched.common.W := by linarith
  have h := W_sq_aLoc_le T data sched
  rw [← mul_div_assoc, le_div_iff₀ hWpos]
  nlinarith

end SqrtDiffusion.Parameters.V3Arith
