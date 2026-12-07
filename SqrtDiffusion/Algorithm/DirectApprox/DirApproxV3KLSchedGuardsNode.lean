import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsBase

/-! # Scalar guards of the v3 KL assembly for a general schedule: the node and validation constants

`docs/implementation/T5-v3-sched-guards.md`.  For every `S : DirApproxSchedData` (with `DirKLSchedCal S`), every `h_f ≤ h ≤ h_c` and every `c_n ∈ [10⁻⁹, 1/2880]`:

* `Knode S h`: the budget `3(ϑ-free part) + (E_c + 4 B h)²` of the computed hull at the exponent `1/32`; it dominates the budget at every `ϑ ≤ 1/32` (`hKn_sched`);
* `knSched S h cn`: the node (and validation) constants (`p = 𝔏₁`, `K = Knode`, `R² = 𝔡₂ + 8K/c_n`);
* `Knode_le`: `K ≤ 1000 J³ d₁ 𝔏₂²`, `gn_guards_sched` (`DirKLNodeGuards`), `hεnB_sched` (`dirKLNodeBoundAt … ≤ ε_n`);
* the scalars of `lem:shift` with `Rs² = (2/c_n)(K + 1 + log(4/c_n))`: `hKR`, `hradius`, `hD` (against `eulerTiltCommonRadius c_n`), `hDq`.

These are the general-schedule versions of `DirApproxV3KLSmallWitnessNodes` (the proofs are the same, with the equalities at `h = h_c` (`a = c_a/(d₂ 𝔏₂⁷)`, `t = (n₀+𝔏₁)𝔏₂³`, `(hε)² = c_a/(d₁𝔏₂¹⁴)`)
replaced by the inequalities `a 𝔡₂ ≤ 𝔏₂⁻⁵`, `t ≤ 𝔡₂`, `𝔡₁ (hε_n)² ≤ 𝔏₂⁻¹³` valid on the whole window). -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

/-- The number `N = J - 1` of panels (`J = N + 1`). -/
abbrev NN (S : DirApproxSchedData) : ℕ := S.J - 1

theorem hNJ (S : DirApproxSchedData) : S.J = NN S + 1 := (Nat.sub_add_cancel S.sched.common.J_pos).symm

/-- The node budget (the `ϑ = 1/32` form: it dominates the budget of the computed hull at every `ϑ ≤ 1/32`). -/
def Knode (S : DirApproxSchedData) (h : ℝ) : ℝ :=
  3 * ((1 / 240) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (NN S + 1) S.L2)
        (coarseTrajectoryDelta (NN S + 1) S.L2 h (S.tol h) S.X.Cstar) (S.Ec h)) +
      (S.Ec h + 4 * dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2

/-- The node radius `R_n² = 𝔡₂ + 8 K/c_n`. -/
def RnSched (S : DirApproxSchedData) (h cn : ℝ) : ℝ := Real.sqrt (S.d2 + 8 * Knode S h / cn)

/-- The node (and validation) constants at the exponent `c_n`. -/
def knSched (S : DirApproxSchedData) (h cn : ℝ) : DirKLNodeConsts where
  p := S.L1
  c := cn
  K := Knode S h
  R := RnSched S h cn
  κp := S.X.κp
  cCov := S.X.cCov

/-- `Rs² = (2/c_n)(K + 1 + log (4/c_n))`. -/
def RsSched (S : DirApproxSchedData) (h cn : ℝ) : ℝ :=
  Real.sqrt (2 / cn * (Knode S h + 1 + Real.log (4 / cn)))

section Node

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

theorem Knode_le : Knode S h ≤ 1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
  have hM := hM16 S
  have hy := h_pos hlo hhi
  have hyT := h_mul_tol hlo hhi
  have hy7 := h_le_inv hlo hhi
  have hT := S.tol_pos h
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have he2 := epsN_sq hlo hhi
  have he0 := S.epsN_nonneg h
  have hEc0 := S.Ec_nonneg h
  have hEce := Ec_le_epsN' hlo hhi G
  have hJ1 := one_le_J S
  have hQ : coarseTrajectoryQ (NN S + 1) S.L2 = 16 * (S.J : ℝ) ^ 3 / S.L2 := by
    unfold coarseTrajectoryQ; rw [← hNJ S]
  have hdl : (coarseTrajectoryDelta (NN S + 1) S.L2 h (S.tol h) S.X.Cstar) ^ 2 ≤ 1 := by
    unfold coarseTrajectoryDelta
    rw [← hNJ S]
    have hdb := delta_bound S.L2 h (S.tol h) (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4) hM hy hyT hy7
      (by have : 0 ≤ coarseTrajectoryA := by unfold coarseTrajectoryA; positivity
          have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
          positivity) (AhJ G) hT
    have hs : (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h * Real.sqrt (S.tol h / S.L2)) ^ 2 =
        (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h) ^ 2 * (S.tol h / S.L2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hs]; exact hdb
  have hu := yu_bound S.L2 h (S.tol h) (coarseTrajectoryQ (NN S + 1) S.L2) c2 (S.J : ℝ) hM hy hyT hy7 (by rw [hQ])
    (c2J G) c2_pos.le (by linarith) hT
  have hey := ey_bound S.L2 h (S.tol h) (S.epsN h) hM hy hyT hy7 he0 he2 hT
  have hw : 4 * dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h ≤ 1 := by
    unfold dirWireDataBound
    have hEy : h * S.Ec h ≤ h * S.epsN h := mul_le_mul_of_nonneg_left hEce hy.le
    nlinarith
  have hP1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h2 : (1:ℝ) ≤ S.d1 := one_le_d1 S
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hd1P : S.d1 ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc S.d1 = 1 * S.d1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hTM : S.tol h / S.L2 ≤ S.d1 * S.L2 ^ 2 := by
    refine (tol_div_L2_le_d1 hlo hhi).trans ?_
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hQT : coarseTrajectoryQ (NN S + 1) S.L2 * (12 * S.tol h) ≤ 192 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) := by
    rw [hQ]
    have : 16 * (S.J : ℝ) ^ 3 / S.L2 * (12 * S.tol h) = 192 * ((S.J : ℝ) ^ 3 * (S.tol h / S.L2)) := by ring
    rw [this]
    have h1 : (S.J : ℝ) ^ 3 * (S.tol h / S.L2) ≤ (S.J : ℝ) ^ 3 * (S.d1 * S.L2 ^ 2) :=
      mul_le_mul_of_nonneg_left hTM (by positivity)
    nlinarith
  have hlog : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hEc2 : S.Ec h ^ 2 ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have := Ec_sq_le_d1 hlo hhi
    linarith
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  rw [← hNJ S] at *
  set P := (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 with hPdef
  set w := 4 * dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h with hwdef
  have hw0 : 0 ≤ w := by
    have : 0 ≤ dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) := by
      unfold dirWireDataBound; positivity
    positivity
  have hsq : (S.Ec h + w) ^ 2 ≤ 2 * S.Ec h ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (S.Ec h - w)]
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  nlinarith [hQT, hdl, hlog, hEc2, hsq, hw2, hd1P, hP1]

omit G hlo hhi in
theorem Knode_nonneg (S : DirApproxSchedData) (h : ℝ) : 0 ≤ Knode S h := by
  have h1 := Real.log_two_gt_d9
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hQ0 : 0 ≤ coarseTrajectoryQ (NN S + 1) S.L2 := by unfold coarseTrajectoryQ; positivity
  have hEc0 := S.Ec_nonneg h
  have hT := S.tol_pos h
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  positivity

omit G hlo hhi in
theorem Knode_ge_one (S : DirApproxSchedData) (h : ℝ) : 1 ≤ Knode S h := by
  have h1 := Real.log_two_gt_d9
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hQ0 : 0 ≤ coarseTrajectoryQ (NN S + 1) S.L2 := by unfold coarseTrajectoryQ; positivity
  have hEc0 := S.Ec_nonneg h
  have hT := S.tol_pos h
  have hlog4 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hsq : 0 ≤ (S.Ec h + 4 * dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2 := sq_nonneg _
  have hQT : 0 ≤ coarseTrajectoryQ (NN S + 1) S.L2 * (12 * S.tol h) := by positivity
  have hd : 0 ≤ (coarseTrajectoryDelta (NN S + 1) S.L2 h (S.tol h) S.X.Cstar) ^ 2 := sq_nonneg _
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  nlinarith [sq_nonneg (S.Ec h)]

/-- `a_h 𝔏₁ M K ≤ 1/8` for `0 ≤ M ≤ 10¹⁵`. -/
theorem aKR_gen {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 1e15) : S.prec h * S.L1 * (M * Knode S h) ≤ 1 / 8 := by
  have hK := Knode_le G hlo hhi
  have haD := S.prec_le_inv_L2_pow_five hhi
  have hx := S.L1_ge
  have hd1 := S.d1_pos
  have hM0' := S.L2_pos
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2 S
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have h48 := L1_pow48 S
  have hL2 := S.L2_pos
  have h4 : S.L1 ^ 32 ≤ S.L2 ^ 4 := by
    calc S.L1 ^ 32 = (S.L1 ^ 8) ^ 4 := by ring
      _ ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by positivity) S.L1_pow_eight_le_L2 4
  have h25 : (104:ℝ) ^ 25 ≤ S.L1 ^ 25 := pow_le_pow_left₀ (by norm_num) hx 25
  have hpos : 0 < S.prec h * S.L1 := mul_pos (S.prec_pos h) S.L1_pos
  have ha0 := S.prec_pos h
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have e1 : S.prec h * S.L1 * (M * Knode S h) ≤ S.prec h * S.L1 * (M * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hpos.le
    exact mul_le_mul_of_nonneg_left hK hM0
  -- a d₁ L₂² = (a d₂) L₂ ≤ L₂⁻⁴
  have hAd : S.prec h * S.d1 * S.L2 ^ 2 ≤ 1 / S.L2 ^ 4 := by
    have e : S.prec h * S.d1 * S.L2 ^ 2 = (S.prec h * S.d2) * S.L2 := by rw [hd2]; ring
    rw [e]
    calc (S.prec h * S.d2) * S.L2 ≤ 1 / S.L2 ^ 5 * S.L2 := mul_le_mul_of_nonneg_right haD hL2.le
      _ = 1 / S.L2 ^ 4 := by field_simp
  have e2 : S.prec h * S.L1 * (M * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) =
      (1000 * M * S.L1 * (S.J : ℝ) ^ 3) * (S.prec h * S.d1 * S.L2 ^ 2) := by ring
  rw [e2] at e1
  refine e1.trans ?_
  have hc0 : 0 ≤ 1000 * M * S.L1 * (S.J : ℝ) ^ 3 := by positivity
  calc (1000 * M * S.L1 * (S.J : ℝ) ^ 3) * (S.prec h * S.d1 * S.L2 ^ 2)
      ≤ (1000 * M * S.L1 * (S.J : ℝ) ^ 3) * (1 / S.L2 ^ 4) := mul_le_mul_of_nonneg_left hAd hc0
    _ ≤ (1000 * M * S.L1 * (2 * S.L1 ^ 2) ^ 3) * (1 / S.L2 ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hJ3 (by positivity)
    _ ≤ 1 / 8 := by
        have e3 : (1000 * M * S.L1 * (2 * S.L1 ^ 2) ^ 3) = 8000 * M * S.L1 ^ 7 := by ring
        rw [e3, mul_one_div, div_le_iff₀ (by positivity)]
        calc 8000 * M * S.L1 ^ 7 ≤ 8000 * 1e15 * S.L1 ^ 7 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
          _ ≤ 1 / 8 * S.L1 ^ 32 := by
              have : S.L1 ^ 32 = S.L1 ^ 7 * S.L1 ^ 25 := by ring
              rw [this]
              have h7 : 0 ≤ S.L1 ^ 7 := by positivity
              have : (8000 * 1e15 : ℝ) ≤ 1 / 8 * 104 ^ 25 := by norm_num
              nlinarith
          _ ≤ 1 / 8 * S.L2 ^ 4 := by linarith

omit G hlo hhi in
theorem RnSched_sq {cn : ℝ} (S : DirApproxSchedData) (h : ℝ) (hcn : 0 < cn) :
    RnSched S h cn ^ 2 = S.d2 + 8 * Knode S h / cn := by
  unfold RnSched
  rw [Real.sq_sqrt]
  have := S.d2_pos
  have := Knode_nonneg S h
  positivity

omit G hlo hhi in
theorem RnSched_ge_sqrt_d2 {cn : ℝ} (S : DirApproxSchedData) (h : ℝ) (hcn : 0 < cn) :
    Real.sqrt S.d2 ≤ RnSched S h cn := by
  unfold RnSched
  apply Real.sqrt_le_sqrt
  have := Knode_nonneg S h
  have : 0 ≤ 8 * Knode S h / cn := by positivity
  linarith

/-- **The node guards at `c_n`.** -/
theorem gn_guards_sched {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) :
    DirKLNodeGuards (schedParams S h) (knSched S h cn) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hK0 := Knode_nonneg S h
  refine ⟨S.prec_pos h, (show (2:ℝ) ≤ S.L1 by linarith [S.L1_ge]), hcn0, Knode_ge_one S h,
    Real.sqrt_nonneg _, ?_, ?_, S.X.κp_gt⟩
  · show S.prec h * S.L1 * RnSched S h cn ^ 2 ≤ 1 / 4
    rw [RnSched_sq S h hcn0]
    have h1 := aL1d2_le hlo hhi
    have hM : 8 / cn ≤ 1e15 := by
      rw [div_le_iff₀ hcn0]; nlinarith
    have h2 := aKR_gen G hlo hhi (M := 8 / cn) (by positivity) hM
    have e : S.prec h * S.L1 * (S.d2 + 8 * Knode S h / cn) = S.prec h * S.L1 * S.d2 + S.prec h * S.L1 * (8 / cn * Knode S h) := by
      field_simp
    rw [e]; linarith
  · show 8 * Knode S h / cn ≤ RnSched S h cn ^ 2
    rw [RnSched_sq S h hcn0]
    have := S.d2_pos
    linarith

/-- The node bound is at most `ε_n` at every `c_n ∈ [10⁻⁹, 1/2880]`. -/
theorem hεnB_sched (kn : DirKLNodeConsts) {cn : ℝ} (hp : kn.p = S.L1) (hc : kn.c = cn) (hκ : kn.κp = S.X.κp)
    (hC : kn.cCov = S.X.cCov) (hcn : 1 / 10 ^ 9 ≤ cn) :
    dirKLNodeBoundAt (schedParams S h) kn (632 * (12 * S.tol h)) ≤ S.epsN h := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hx := S.L1_ge
  have hk := hκp_le S
  have hM := hM_big S
  have ht1 := tol_ge_one hlo hhi
  have hsa : Real.sqrt (S.prec h) * S.tol h = S.E h / S.L2 :=
    S.sched.retainedCal_sqrt_precision_mul_tolerance h
  have hE0 : 0 ≤ S.E h := S.sched.retainedCal_E_nonneg h
  have hL2 := S.L2_pos
  have hEeps : S.E h ≤ S.epsN h := by
    have h1 := G.compBounds.Kest_ge
    show S.E h ≤ S.A.Kest * S.E h
    nlinarith
  have ha0 := S.prec_pos h
  have hκ0 : 0 < S.X.κp := by linarith [S.X.κp_gt]
  have hsq0 : 0 ≤ Real.sqrt (S.prec h) := Real.sqrt_nonneg _
  have hEeq : S.E h = S.L2 * (Real.sqrt (S.prec h) * S.tol h) := by rw [hsa]; field_simp
  have hcC1 : S.X.cCov ≤ 1 := by linarith [S.X.cCov_le, S.X.κ_le]
  have hcC0 := S.X.cCov_pos
  refine le_trans ?_ hEeps
  unfold dirKLNodeBoundAt Tests.approxMomProbeOffset Tests.approxMomProbeSlope
  rw [hp, hc, hκ, hC, hEeq]
  have hNn0 : 0 ≤ 32 * (1 + 1 / cn) := by positivity
  have hNn : 32 * (1 + 1 / cn) ≤ 3.3e10 := by
    have h1 : 1 / cn ≤ 10 ^ 9 := by
      rw [div_le_iff₀ hcn0]
      have : (1 : ℝ) / 10 ^ 9 ≤ cn := hcn
      nlinarith
    nlinarith
  show S.X.κp * (32 * (1 + 1 / cn) * Real.sqrt (S.prec h * S.L1)) * Real.exp (-cn * kn.R ^ 2 / 8) +
      S.X.cCov * Real.sqrt (S.prec h) * S.tol h +
      S.X.κp * (32 * (1 + 1 / cn) * Real.sqrt (S.prec h * S.L1)) * (632 * (12 * S.tol h)) ≤ _
  have hexp : Real.exp (-cn * kn.R ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ cn * kn.R ^ 2 := by positivity
    linarith
  have hsx : Real.sqrt (S.prec h * S.L1) ≤ Real.sqrt (S.prec h) * S.L1 := by
    rw [Real.sqrt_mul ha0.le]
    have : Real.sqrt S.L1 ≤ S.L1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_left this hsq0
  set sa := Real.sqrt (S.prec h) with hsa_def
  set t := S.tol h with ht_def
  set x := S.L1 with hx_def
  set Nn := 32 * (1 + 1 / cn) with hNn_def
  set s0 := Real.sqrt (S.prec h * x) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  have e1 : S.X.κp * (Nn * s0) * Real.exp (-cn * kn.R ^ 2 / 8) ≤ S.X.κp * (Nn * (sa * x)) * 1 := by
    apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsx hNn0) hκ0.le
  have e2 : S.X.κp * (Nn * s0) * (632 * (12 * t)) ≤ S.X.κp * (Nn * (sa * x)) * (7584 * t) := by
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsx hNn0) hκ0.le
  have hsat : 0 ≤ sa * t := by positivity
  have e3 : S.X.cCov * sa * t ≤ 1 * (sa * t) := by nlinarith
  have key : S.X.κp * (Nn * (sa * x)) * 1 + S.X.κp * (Nn * (sa * x)) * (7584 * t) +
      1 * (sa * t) ≤ S.L2 * (sa * t) := by
    have h1 : S.X.κp * x ≤ x * x / 4225 := by nlinarith
    have h2 : S.X.κp * (Nn * (sa * x)) * 1 ≤ S.X.κp * (Nn * (sa * x)) * t := by
      apply mul_le_mul_of_nonneg_left ht1 (by positivity)
    have h3 : S.X.κp * (Nn * (sa * x)) * t + S.X.κp * (Nn * (sa * x)) * (7584 * t) =
        (S.X.κp * x) * (sa * t) * (Nn * 7585) := by ring
    have h4 : (S.X.κp * x) * (sa * t) * (Nn * 7585) ≤ (x * x / 4225) * (sa * t) * (Nn * 7585) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hsat
    have h5 : (x * x / 4225) * (Nn * 7585) ≤ S.L2 - 1 := by
      have : (x * x / 4225) * (Nn * 7585) ≤ (x * x / 4225) * (3.3e10 * 7585) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have h6 : (x * x / 4225) * (sa * t) * (Nn * 7585) ≤ (S.L2 - 1) * (sa * t) := by
      have : (x * x / 4225) * (sa * t) * (Nn * 7585) = ((x * x / 4225) * (Nn * 7585)) * (sa * t) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h5 hsat
    nlinarith
  linarith

omit G hlo hhi in
/-- The `Knode` constant dominates the `ϑ`-budget of the computed hull at every exponent `ϑ ∈ [0, 1/32]`. -/
theorem hKn_sched (S : DirApproxSchedData) (h : ℝ) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 1 / 32) :
    3 * ((2 * ϑ / 15) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget ϑ (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (NN S + 1) S.L2)
        (coarseTrajectoryDelta (NN S + 1) S.L2 h (S.tol h) S.X.Cstar) (S.Ec h)) +
      (S.Ec h + 4 * dirWireDataBound (NN S) S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2 ≤ Knode S h := by
  unfold Knode SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget retainedTrajCCBudget
  have h := sq_nonneg (S.Ec h)
  nlinarith

omit G hlo hhi in
theorem log_four_div_le {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    0 ≤ Real.log (4 / cn) ∧ Real.log (4 / cn) ≤ 23 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ hcn0]; linarith
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have h3 : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h5 : (2.7 : ℝ) ^ 23 ≤ Real.exp 1 ^ 23 := pow_le_pow_left₀ (by norm_num) h4 23
    rw [h3]
    have h6 : 4 / cn ≤ 4e9 := by
      rw [div_le_iff₀ hcn0]
      have : (1 : ℝ) / 10 ^ 9 ≤ cn := hcn
      nlinarith
    have h7 : (4e9 : ℝ) ≤ 2.7 ^ 23 := by norm_num
    linarith

omit G hlo hhi in
theorem RsSched_sq {cn : ℝ} (S : DirApproxSchedData) (h : ℝ) (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    RsSched S h cn ^ 2 = 2 / cn * (Knode S h + 1 + Real.log (4 / cn)) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hl := log_four_div_le hcn hcn1
  have hK := Knode_nonneg S h
  unfold RsSched
  rw [Real.sq_sqrt]
  exact mul_nonneg (by positivity) (by linarith [hl.1])

omit G hlo hhi in
theorem hKR_sched {cn : ℝ} (S : DirApproxSchedData) (h : ℝ) (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    Knode S h ≤ RsSched S h cn ^ 2 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  rw [RsSched_sq S h hcn hcn1]
  have := log_four_div_le hcn hcn1
  have hK := Knode_nonneg S h
  have h2 : 1 ≤ 2 / cn := by rw [le_div_iff₀ hcn0]; linarith
  nlinarith

omit G hlo hhi in
theorem hrad_sched {cn : ℝ} (S : DirApproxSchedData) (h : ℝ) (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    (knSched S h cn).K + 1 + Real.log (4 / (knSched S h cn).c) ≤ (knSched S h cn).c * RsSched S h cn ^ 2 / 2 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  rw [RsSched_sq S h hcn hcn1]
  show Knode S h + 1 + Real.log (4 / cn) ≤ cn * (2 / cn * (Knode S h + 1 + Real.log (4 / cn))) / 2
  apply le_of_eq
  field_simp

theorem hDq_sched {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) :
    (56 / 3 * h * S.epsN h) ^ 2 / (knSched S h cn).c ≤ 1 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hU := U_sq_le hlo hhi
  have hM := hM16 S
  have hL2h := L2_huge S
  show (56 / 3 * h * S.epsN h) ^ 2 / cn ≤ 1
  have e1 : (56 / 3 * h * S.epsN h) ^ 2 = (56 / 3) ^ 2 * (h * S.epsN h) ^ 2 := by ring
  rw [e1]
  have h2 : 1 / S.L2 ^ 13 ≤ 1 / 1e100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 13 := pow_ge_self S.L2 (by linarith) 13 (by norm_num)
    linarith
  rw [div_le_one hcn0]
  have h3 : (56 / 3 : ℝ) ^ 2 * (h * S.epsN h) ^ 2 ≤ (56 / 3) ^ 2 * (1 / 1e100) :=
    mul_le_mul_of_nonneg_left (hU.trans h2) (by positivity)
  have h4 : (56 / 3 : ℝ) ^ 2 * (1 / 1e100) ≤ 1 / 10 ^ 9 := by norm_num
  linarith

theorem hD_sched {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    56 / 3 * h * S.epsN h * RsSched S h cn ≤ min (Real.log 2) (eulerTiltCommonRadius (knSched S h cn).c) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hM := hM16 S
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hK := Knode_le G hlo hhi
  have hK0 := Knode_nonneg S h
  have hUd := U_sq_d1 hlo hhi
  have hlg := log_four_div_le hcn hcn1
  have hx := S.L1_ge
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2 S
  have hJ1 := one_le_J S
  have hL2h := L2_huge S
  have hU0 := U_nonneg hlo hhi
  have hz0 : 0 ≤ 56 / 3 * h * S.epsN h * RsSched S h cn := by
    have := h_pos hlo hhi; have := S.epsN_nonneg h; unfold RsSched; positivity
  have hP : (1:ℝ) ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h2 : (1:ℝ) ≤ S.d1 := one_le_d1 S
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h6 := L1_pow6_le S
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have h7 : (S.J : ℝ) ^ 3 ≤ 8 * S.L2 := by nlinarith
  have hinvc : 2 / cn ≤ 2e9 := by
    rw [div_le_iff₀ hcn0]
    have : (1 : ℝ) / 10 ^ 9 ≤ cn := hcn
    nlinarith
  have hz2 : (56 / 3 * h * S.epsN h * RsSched S h cn) ^ 2 ≤ 1e-60 := by
    have e1 : (56 / 3 * h * S.epsN h * RsSched S h cn) ^ 2 =
        (56 / 3) ^ 2 * (h * S.epsN h) ^ 2 * RsSched S h cn ^ 2 := by ring
    rw [e1, RsSched_sq S h hcn hcn1]
    have hKb : Knode S h + 1 + Real.log (4 / cn) ≤ 1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) := by nlinarith
    have hKb0 : 0 ≤ Knode S h + 1 + Real.log (4 / cn) := by linarith
    have h5' : 2 / cn * (Knode S h + 1 + Real.log (4 / cn)) ≤ 2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) :=
      mul_le_mul hinvc hKb hKb0 (by norm_num)
    have hUU : 0 ≤ (h * S.epsN h) ^ 2 := sq_nonneg _
    have e2 : (56 / 3) ^ 2 * (h * S.epsN h) ^ 2 * (2 / cn * (Knode S h + 1 + Real.log (4 / cn))) ≤
        (56 / 3) ^ 2 * (h * S.epsN h) ^ 2 * (2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) :=
      mul_le_mul_of_nonneg_left h5' (by positivity)
    refine e2.trans ?_
    have e3 : (56 / 3) ^ 2 * (h * S.epsN h) ^ 2 * (2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) =
        ((56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 * S.L2 ^ 2) * (S.d1 * (h * S.epsN h) ^ 2) := by ring
    rw [e3]
    have h8 : ((56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 * S.L2 ^ 2) * (S.d1 * (h * S.epsN h) ^ 2) ≤
        ((56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 * S.L2 ^ 2) * (1 / S.L2 ^ 13) :=
      mul_le_mul_of_nonneg_left hUd (by positivity)
    refine h8.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h12 : S.L2 ^ 3 ≤ S.L2 ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hJ3' : 0 ≤ (S.J : ℝ) ^ 3 := by positivity
    calc (56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 * S.L2 ^ 2
        ≤ (56 / 3) ^ 2 * 2e9 * 1024 * (8 * S.L2) * S.L2 ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = ((56 / 3) ^ 2 * 2e9 * 1024 * 8) * S.L2 ^ 3 := by ring
      _ ≤ 1e-60 * S.L2 ^ 13 := by
          have h10 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 10 := by
            have : S.L2 ≤ S.L2 ^ 10 := pow_ge_self S.L2 (by linarith) 10 (by norm_num)
            linarith
          have h13 : S.L2 ^ 13 = S.L2 ^ 3 * S.L2 ^ 10 := by ring
          rw [h13]
          have h3 : 0 ≤ S.L2 ^ 3 := by positivity
          have : ((56 / 3 : ℝ) ^ 2 * 2e9 * 1024 * 8) ≤ 1e-60 * 10 ^ 100 := by norm_num
          nlinarith
  have hv : 56 / 3 * h * S.epsN h * RsSched S h cn ≤ 1e-30 := by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith
  have hlog2 := Real.log_two_gt_d9
  unfold eulerTiltCommonRadius
  show _ ≤ min (Real.log 2) (min 1 (min (cn / 2304) (Real.sqrt cn / 768)))
  refine le_min (by linarith) (le_min (by linarith) (le_min (by linarith) ?_))
  have hs : cn ≤ Real.sqrt cn := by
    calc cn = Real.sqrt (cn ^ 2) := (Real.sqrt_sq hcn0.le).symm
      _ ≤ Real.sqrt cn := Real.sqrt_le_sqrt (by nlinarith)
  linarith

end Node

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
