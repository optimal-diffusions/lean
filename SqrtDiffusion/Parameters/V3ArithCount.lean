import SqrtDiffusion.Parameters.V3ArithTable
import SqrtDiffusion.Complexity.V3Count.Main

/-! # The arithmetic hypotheses of `count_of_virtual_failures`, from the table

`docs/implementation/V3-arith.md`.  For a table `T : EarlyChoiceV3`, every problem data and every schedule:

* `aux_small`: `AuxDisplacementSmall S c_v` (`A C_* J⁴ ≤ √(c_v 𝔏₂)/4`);
* `hexp_table`: `e^{-𝔏₁} ≤ h_f²`;
* `count_of_table`: `count_of_virtual_failures` with `DirKLSchedCal`, `DirKLSchedCalLast`, `AuxDisplacementSmall`, `cv ≤ κ/32000`, `hexp` all discharged.
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion.Complexity.V3Count
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The schedule data of the v3 table. -/
abbrev EarlyChoiceV3.S (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data) : DirApproxSchedData :=
  T.toEarlyChoice.schedData data sched

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

theorem cv_le_one : T.P.cv ≤ 1 := by
  have h := T.hcv
  have hκ := T.X.κ_le
  have : T.X.κ / 32000 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  linarith

/-- The requirement of the table, as a lower bound on `𝔏₁`. -/
theorem req_le_L1 {x : ℝ} (hx : x ≤ v3CL1Min T.c T.X T.P) : x ≤ (T.S data sched).L1 :=
  hx.trans (T.hCL1_v3.trans (T.S data sched).sched.common.arith_CL1_le_L1)

theorem req_le_CL1 {x : ℝ} (hx : x ≤ v3CL1Min T.c T.X T.P) : x ≤ T.c.CL1 := hx.trans T.hCL1_v3

/-- **`AuxDisplacementSmall S c_v`** (`|β_g| ≪ √L_h`, i.e. `A C_* J⁴ ≤ √(c_v 𝔏₂)/4`), for every data in the regime. -/
theorem aux_small : AuxDisplacementSmall (T.S data sched) T.P.cv := by
  unfold AuxDisplacementSmall
  set S := T.S data sched with hS
  have hcv0 := T.P.cv_pos
  have hcv1 := cv_le_one T
  have hreq : reqAux T.c T.X T.P ≤ S.L1 :=
    req_le_L1 T data sched ((le_max_left _ _))
  have hL1 : 1 ≤ S.L1 := S.one_lt_L1.le
  have hJ : (S.J : ℝ) ≤ 2 * (S.c.C0 * S.L1) := S.sched.common.retainedCal_J_le
  have hC0 := S.c.one_le_C0
  have hCs : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
  have hA := coarseTrajectoryA_pos
  have hJ0 : (0 : ℝ) ≤ S.J := Nat.cast_nonneg _
  have hJ4 : (S.J : ℝ) ^ 4 ≤ 16 * (S.c.C0 ^ 4 * S.L1 ^ 4) := by
    have := pow_le_pow_left₀ hJ0 hJ 4
    calc (S.J : ℝ) ^ 4 ≤ (2 * (S.c.C0 * S.L1)) ^ 4 := this
      _ = 16 * (S.c.C0 ^ 4 * S.L1 ^ 4) := by ring
  -- Q ≤ c_v 𝔏₁
  set Q : ℝ := 64 * coarseTrajectoryA * S.X.Cstar * S.c.C0 ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQle : Q ≤ T.P.cv * S.L1 := by
    have h1 : Q / T.P.cv ≤ S.L1 := hreq
    rwa [div_le_iff₀ hcv0, mul_comm] at h1
  -- √(c_v 𝔏₂) ≥ √c_v 𝔏₁^16
  have hCL2 : 32 ≤ S.c.CL2 := T.CL2_ge
  have hL2 : S.L1 ^ 32 ≤ S.L2 := S.L1_pow_le_L2 hCL2
  have hsq : S.L1 ^ 16 ≤ Real.sqrt S.L2 := by
    apply Real.le_sqrt_of_sq_le
    have : (S.L1 ^ 16) ^ 2 = S.L1 ^ 32 := by ring
    rw [this]; exact hL2
  have hsc : Real.sqrt T.P.cv * S.L1 ^ 16 ≤ Real.sqrt (T.P.cv * S.L2) := by
    rw [Real.sqrt_mul hcv0.le]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hcvs : T.P.cv ≤ Real.sqrt T.P.cv := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h4 : S.L1 ^ 5 ≤ S.L1 ^ 16 := pow_le_pow_right₀ hL1 (by norm_num)
  have h5 : 0 ≤ S.L1 ^ 4 := by positivity
  calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4
      ≤ coarseTrajectoryA * S.X.Cstar * (16 * (S.c.C0 ^ 4 * S.L1 ^ 4)) :=
        mul_le_mul_of_nonneg_left hJ4 (by positivity)
    _ = Q / 4 * S.L1 ^ 4 := by rw [hQ]; ring
    _ ≤ (T.P.cv * S.L1) / 4 * S.L1 ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ h5
        linarith
    _ ≤ (Real.sqrt T.P.cv * S.L1 ^ 16) / 4 := by
        have : T.P.cv * S.L1 * S.L1 ^ 4 = T.P.cv * S.L1 ^ 5 := by ring
        have h6 : T.P.cv * S.L1 ^ 5 ≤ Real.sqrt T.P.cv * S.L1 ^ 16 :=
          mul_le_mul hcvs h4 (by positivity) (Real.sqrt_nonneg _)
        nlinarith
    _ ≤ Real.sqrt (T.P.cv * S.L2) / 4 := by linarith

/-- **`e^{-𝔏₁} ≤ h_f²`** ("`𝔡₂² 𝔏₂⁸ e^{-c𝔏₁} ≤ 1` once `C_{𝔏₁}` is large"), for every data in the regime. -/
theorem hexp_table : Real.exp (-1 * (T.S data sched).L1) ≤ (T.S data sched).hF ^ 2 := by
  set S := T.S data sched with hS
  have hr : budgetReq 1 (Real.exp 2) (10 * T.c.CL2 + 2) 2 ≤ T.c.CL1 := (reqExp_le T.c T.X T.P).trans T.hCL1_v3
  have hK : 1 ≤ Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  have hmul := S.sched.common.arith_mul_exp_le (θ := 1) (K := Real.exp 2) (m := 10 * T.c.CL2 + 2) (e := 2)
    one_pos hK hr
  simp only [Nat.cast_ofNat] at hmul
  have hF : S.hF = 1 / (S.L2 ^ 4 * S.d2) := rfl
  have hd : S.d2 ≤ Real.exp 1 * Real.exp S.sched.common.L0 * S.L1 ^ (T.c.CL2 + 1) := S.sched.common.arith_d2_le
  have hd0 := S.d2_pos
  have hL2 : S.L2 = S.L1 ^ T.c.CL2 := rfl
  have e1 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp S.sched.common.L0 ^ 2 = Real.exp (2 * S.sched.common.L0) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hd2 : S.d2 ^ 2 ≤ Real.exp 2 * Real.exp (2 * S.sched.common.L0) * S.L1 ^ (2 * T.c.CL2 + 2) := by
    have := pow_le_pow_left₀ hd0.le hd 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, e1, e2, ← pow_mul]
    ring_nf
  have key : (S.L2 ^ 4 * S.d2) ^ 2 ≤ Real.exp 2 * S.L1 ^ (10 * T.c.CL2 + 2) * Real.exp (2 * S.sched.common.L0) := by
    have : (S.L2 ^ 4 * S.d2) ^ 2 = S.L1 ^ (8 * T.c.CL2) * S.d2 ^ 2 := by
      rw [mul_pow, ← pow_mul, hL2, ← pow_mul]; ring_nf
    rw [this]
    calc S.L1 ^ (8 * T.c.CL2) * S.d2 ^ 2
        ≤ S.L1 ^ (8 * T.c.CL2) * (Real.exp 2 * Real.exp (2 * S.sched.common.L0) * S.L1 ^ (2 * T.c.CL2 + 2)) :=
          mul_le_mul_of_nonneg_left hd2 (by have := S.L1_pos; positivity)
      _ = Real.exp 2 * S.L1 ^ (10 * T.c.CL2 + 2) * Real.exp (2 * S.sched.common.L0) := by ring_nf
  rw [hF, div_pow, one_pow, le_div_iff₀ (by have := S.L2_pos; positivity)]
  have hneg : -1 * S.L1 = -(1 * S.L1) := by ring
  rw [hneg]
  calc Real.exp (-(1 * S.L1)) * (S.L2 ^ 4 * S.d2) ^ 2
      ≤ Real.exp (-(1 * S.L1)) * (Real.exp 2 * S.L1 ^ (10 * T.c.CL2 + 2) * Real.exp (2 * S.sched.common.L0)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = Real.exp 2 * S.L1 ^ (10 * T.c.CL2 + 2) * Real.exp (2 * S.sched.common.L0) * Real.exp (-(1 * S.L1)) := by ring
    _ ≤ 1 := hmul

section Count

variable {prior : Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d))} [IsProbabilityMeasure prior]
variable {score : ℝ → EuclideanSpace ℝ (Fin (T.S data sched).data.d) → EuclideanSpace ℝ (Fin (T.S data sched).data.d)}

/-- **`prop:count` for the table** (`count_of_virtual_failures` with `DirKLSchedCal`, `DirKLSchedCalLast`, `c_v ≤ κ/32000`, `AuxDisplacementSmall` and `e^{-𝔏₁} ≤ h_f²`
discharged by `EarlyChoice.cal`, `calLast`, `T.hcv`, `aux_small`, `hexp_table`).  Remaining hypotheses: the prior, the intrinsic dimension, the measurable approximate score with the
score error assumption, and the linked run (the interface `V3Run.Linked`). -/
theorem count_of_table
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin (T.S data sched).data.d)) (T.S data sched).data.delta prior.support ≤
      (T.S data sched).data.dstar)
    (hscore : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log (T.S data sched).data.delta / 2) εsc)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℝ → Ω → EuclideanSpace ℝ (Fin (T.S data sched).data.d)}
    (hZm : ∀ p ∈ (Algorithm.V3Grid.ofReference (T.S data sched).sched).coarse,
      Measurable (Z ((Algorithm.V3Grid.ofReference (T.S data sched).sched).start p)))
    (hZ : ∀ p ∈ (Algorithm.V3Grid.ofReference (T.S data sched).sched).coarse,
      μ.map (Z ((Algorithm.V3Grid.ofReference (T.S data sched).sched).start p)) =
        Channel.outputLaw prior ((Algorithm.V3Grid.ofReference (T.S data sched).sched).start p))
    (run : Ω → V3Run (T.S data sched))
    (hlink : ∀ ω, V3Run.Linked prior score (run ω) Z ω) :
    (∀ ω, ((run ω).toHistory score).queryCount (T.S data sched).sched.common.localAllowance ≤
      (Algorithm.V3Grid.ofReference (T.S data sched).sched).Qgood (T.S data sched).sched.common.localAllowance
        (virtualFailure (T.S data sched) prior T.P.cv Z ω)) ∧
    (∀ ω p, (run ω).rejected score p → 2 * (T.S data sched).hF < (Algorithm.V3Grid.ofReference (T.S data sched).sched).mesh p.1) ∧
    (Algorithm.V3Grid.ofReference (T.S data sched).sched).W0 (T.S data sched).sched.common.localAllowance ≤
      (T.S data sched).sched.n0 * (T.S data sched).L2 ^ Algorithm.V3GridCountSchedule.CW0 T.c ∧
    ∫ ω, ((Algorithm.V3Grid.ofReference (T.S data sched).sched).Qgood (T.S data sched).sched.common.localAllowance
        (virtualFailure (T.S data sched) prior T.P.cv Z ω) -
        (Algorithm.V3Grid.ofReference (T.S data sched).sched).W0 (T.S data sched).sched.common.localAllowance) ^ 2 ∂μ ≤
      (T.S data sched).data.dstar * (T.S data sched).L2 ^
        Algorithm.V3GridCountSchedule.CV T.c (virtualFailureExponent (T.S data sched) T.P.cv) :=
  count_of_virtual_failures (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched) hprior hdim hscore εsc hass
    T.P.cv_pos T.hcv (aux_small T data sched) (hexp_table T data sched) μ hZm hZ run hlink

end Count

end SqrtDiffusion.Parameters.V3Arith
