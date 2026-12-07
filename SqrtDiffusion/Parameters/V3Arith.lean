import SqrtDiffusion.Parameters.V3ArithKL

/-! # `v3_arith`: the arithmetic hypotheses of the v3 main-theorem pieces, from the table

`docs/implementation/V3-arith.md`.  For `T : EarlyChoiceV3` (`V3ArithTable`), every problem data and every schedule, `v3_arith` bundles

* the two calibration hypotheses of `count_of_virtual_failures` (`aux`, `hexp`);
* every arithmetic hypothesis of `main_final` and of `firstException_claimC` (`LC_eta`, `CA_eta`, `loc`, `init`, `xW`, `tail`, `span`, `W0`, `V0`, ...);
* the scalar facts of `KLScales.ofParameters` that are not hypotheses of `thm:kl` (`W0_lt_W`, `W0_le_Lam`, `hk`, ...) and `L₀ ≤ B²`.

`main_final_of_table` is `main_final` with all of these discharged: only the four claims `MainClaims`, the score error `ε_sc ≥ 0`, the cap `N > 0` and the output law remain.
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3Comparison
open SqrtDiffusion.Complexity.V3Count

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

theorem L0_le_Bof_sq : sched.common.L0 ≤ Bof T data sched ^ 2 := by
  have hL0 := sched.common.one_lt_L0
  have hCB := T.one_le_CB
  have hn := sched.n0_pos
  have hdn : 1 ≤ data.dstar / sched.n0 := by
    rw [le_div_iff₀ hn]; linarith [sched.n0_le_dstar]
  unfold Bof
  have e : (T.CB * Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp) ^ 2 =
      T.CB ^ 2 * (data.dstar / sched.n0) * sched.common.L0 ^ (2 * T.bexp) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm T.bexp 2]
  rw [e]
  have h4 : sched.common.L0 ≤ sched.common.L0 ^ (2 * T.bexp) := by
    calc sched.common.L0 = sched.common.L0 ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL0.le (by have := T.one_le_bexp; omega)
  have h5 : 1 ≤ T.CB ^ 2 * (data.dstar / sched.n0) := by nlinarith
  have h6 : 0 ≤ sched.common.L0 ^ (2 * T.bexp) := by positivity
  nlinarith

/-- **The arithmetic of the v3 main-theorem pieces** (for a fixed table, data and schedule). -/
structure V3ArithFacts : Prop where
  -- `count_of_virtual_failures`
  cv_pos : 0 < T.P.cv
  cv_le : T.P.cv ≤ (T.S data sched).X.κ / 32000
  aux : AuxDisplacementSmall (T.S data sched) T.P.cv
  hexp : Real.exp (-1 * (T.S data sched).L1) ≤ (T.S data sched).hF ^ 2
  -- `main_final`, `firstException_claimC`
  span : (T.G data sched).span ≤ Cu T.c * sched.common.L1
  span_L0 : (T.G data sched).span ≤ (Cu T.c * T.c.CL1) * sched.common.L0
  Cu_nonneg : 0 ≤ Cu T.c
  B_nonneg : 0 ≤ Bof T data sched
  LC_eta : LCof T data sched / sched.eta ≤ Bof T data sched ^ 2
  CA_eta : T.P.CA / sched.eta * (sched.common.uMax - sched.common.uMin) ≤ Bof T data sched ^ 2
  aLoc_nonneg : 0 ≤ aLocOf T data sched
  loc : (sched.common.W : ℝ) * aLocOf T data sched ≤ data.xi ^ 2
  εinit_nonneg : 0 ≤ εinitOf T data sched
  init : εinitOf T data sched ≤ data.xi ^ 2
  xW : data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) ≤ data.xi ^ 2
  tail : exceptionTail (T.S data sched) (T.G data sched) ≤ data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ))
  W0_nonneg : 0 ≤ (T.G data sched).W0 sched.common.localAllowance
  W0_le : (T.G data sched).W0 sched.common.localAllowance ≤ sched.n0 * Lc T data sched
  V0_nonneg : 0 ≤ V0of T data sched
  V0_le : V0of T data sched ≤ (sched.n0 * Lc T data sched) ^ 2
  -- `thm:kl`
  one_le_CB : 1 ≤ T.CB
  one_le_bexp : 1 ≤ T.bexp
  L0_le_B_sq : sched.common.L0 ≤ Bof T data sched ^ 2
  W0_lt_W : (T.G data sched).W0 sched.common.localAllowance < (sched.common.W : ℝ)
  W0_le_Lam : (T.G data sched).W0 sched.common.localAllowance ≤ sched.n0 * sched.common.L2 ^ kexp T data sched
  hk : T.c.CL2 + T.c.CW + 1 ≤ T.c.CL2 * kexp T data sched

/-- **`v3_arith`**: for the v3 table, every problem data and every complexity parameter `√d⋆ ≤ n₀ ≤ d⋆`, all the arithmetic hypotheses listed in `V3ArithFacts` hold. -/
theorem v3_arith : V3ArithFacts T data sched where
  cv_pos := T.P.cv_pos
  cv_le := T.hcv
  aux := aux_small T data sched
  hexp := hexp_table T data sched
  span := span_le_Cu T data sched
  span_L0 := by
    have h := span_le_Cu T data sched
    have e : sched.common.L1 = T.c.CL1 * sched.common.L0 := rfl
    rw [e] at h
    calc (T.G data sched).span ≤ Cu T.c * (T.c.CL1 * sched.common.L0) := h
      _ = (Cu T.c * T.c.CL1) * sched.common.L0 := by ring
  Cu_nonneg := by have := T.c.one_le_CT; unfold Cu; positivity
  B_nonneg := Bof_nonneg T data sched
  LC_eta := LC_div_eta_le T data sched
  CA_eta := CA_window_le T data sched
  aLoc_nonneg := aLoc_nonneg T data sched
  loc := W_aLoc_le T data sched
  εinit_nonneg := by
    have := T.c.one_le_CT
    have := one_le_W T data sched
    have := data.xi_pos
    unfold εinitOf; positivity
  init := init_le T data sched
  xW := xW_le T data sched
  tail := tail_le T data sched
  W0_nonneg := W0_nonneg_table T data sched
  W0_le := W0_le_Lc T data sched
  V0_nonneg := V0_nonneg T data sched
  V0_le := V0_le_Lc T data sched
  one_le_CB := T.one_le_CB
  one_le_bexp := T.one_le_bexp
  L0_le_B_sq := L0_le_Bof_sq T data sched
  W0_lt_W := W0_lt_W_table T data sched
  W0_le_Lam := W0_le_Lam_table T data sched
  hk := hk_table T data sched

/-- **Universal existence with the arithmetic facts**: there is a v3 table all of whose instances (every `data`, every reference schedule) satisfy `V3ArithFacts`. -/
theorem exists_table_with_arith : ∃ T : EarlyChoiceV3, ∀ (data : ProblemData) (sched : ReferenceSchedule T.c data), V3ArithFacts T data sched :=
  ⟨EarlyChoiceV3.ofEarly KLParamTable.earlyChoice64, fun data sched => v3_arith _ data sched⟩

/-- **`main_final` for the table**: the arithmetic hypotheses `hB`, `haLoc`, `hW`, `hεinit`, `hη`, `hCA`, `hu`, `hξ0`, `hξ1`, `hB1`, `hB2`, `hinit`, `hloc`, `hxW`, `hW0` of `main_final` are
discharged from the table (`v3_arith`); the parameters of `MainClaims` are the table values (`B`, `L_C`, `a_loc`, `ε_init`, `L_c`, `V₀`, `C_A`, `C_x`).  Remaining: the four claims
(`MainClaims`), `a`, `hσ`, the cap `N > 0`, `ε_sc ≥ 0` and the output law `hcomp`. -/
theorem main_final_of_table
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace.CountablyGenerated (X i)]
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : MeasureTheory.Measure (Π i : Finset.Iic 0, X i)} [MeasureTheory.IsProbabilityMeasure μ]
    {κc : (i : ℕ) → ProbabilityTheory.Kernel (Π j : Finset.Iic i, X j) (X (i + 1))} [∀ i, ProbabilityTheory.IsMarkovKernel (κc i)] {n : ℕ}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {q : ℝ → MeasureTheory.Measure E}
    {R : ComparisonRun P q sched.common.uMin sched.common.uMax μ κc n} {K : R.Markov}
    {κi : (i : ℕ) → ProbabilityTheory.Kernel (Π j : Finset.Iic i, X j) (X (i + 1))} [∀ i, ProbabilityTheory.IsMarkovKernel (κi i)]
    {σ : (i : ℕ) → (Π j : Finset.Iic i, X j) → Bool} {φ : ℝ → E → ENNReal} {εsc N : ℝ}
    (C : MainClaims R K κi σ φ sched.eta data.xi εsc (sched.common.W : ℝ) N
      ((T.G data sched).W0 sched.common.localAllowance) (V0of T data sched) sched.n0 (Lc T data sched)
      T.P.CA (aLocOf T data sched) (εinitOf T data sched) (LCof T data sched) T.P.Cx)
    (a : ∀ i, X i) (hσ : ∀ i, Measurable (σ i))
    {F : Type*} [MeasurableSpace F] (out : Hist X n → F) (hout : Measurable out)
    (πδ : MeasureTheory.Measure F) [MeasureTheory.IsProbabilityMeasure πδ]
    (hcomp : (finiteHistoryLaw μ κc n).map out = πδ) (hεsc : 0 ≤ εsc) (hN : 0 < N) :
    totalVariationDistance ((finiteHistoryLaw μ κi n).map out) πδ ≤
      5 * data.xi + 4 * (Bof T data sched * εsc) + 3 * (sched.n0 * Lc T data sched) / N := by
  have F := v3_arith T data sched
  have hW1 := one_le_W T data sched
  exact main_final C a hσ F.aLoc_nonneg (by linarith) F.εinit_nonneg sched.eta_pos
    (T.P.CA_nonneg) (sched.common.uMin_lt_uMax.le) out hout πδ hcomp (Bof T data sched) F.B_nonneg hεsc
    data.xi_pos.le (by linarith [data.xi_lt_quarter]) hN F.W0_nonneg F.LC_eta F.CA_eta F.init F.loc F.xW

end SqrtDiffusion.Parameters.V3Arith
