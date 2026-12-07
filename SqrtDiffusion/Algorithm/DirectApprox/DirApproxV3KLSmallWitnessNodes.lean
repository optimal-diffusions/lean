import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSmallWitnessGuards

/-! # Witness at a small exponent: the node and validation constants with `c_n ≤ ϑ/90`

`docs/implementation/T5-v3-small-witness.md`, Section 2, item C.  The committed witness has the node constants `knS` with `c = 1/2880`
(`= (1/32)/90`).  At the exponent `ϑ` the field `hcn : kn.c ≤ ϑ/90` forces `c ≤ 1/936000` at `ϑ = 1/10400`.  Here for every `c_n ∈ [10⁻⁹, 1/2880]`:

* `knSm cn`: `p = 𝔏₁`, `K = Knode` (the `1/32` value, which dominates the budget at every `ϑ ≤ 1/32`: `hKn_sm`), `R² = 𝔡₂ + 8 K/c_n`, `κ_p`, `c_cov`;
* `gn_guards_sm` (`DirKLNodeGuards`), `hεnB_sm` (`dirKLNodeBoundAt … ≤ ε_n`), and the `lem:shift` scalars with `Rs² = (2/c_n)(K + 1 + log (4/c_n))`:
  `hKR`, `hradius`, `hD` (against `eulerTiltCommonRadius c_n = c_n/2304`), `hDq`.

Every margin is a power of `𝔏₂ ≥ 10¹⁰⁰` against polynomials in `1/c_n ≤ 10⁹`. -/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

/-- The node radius `R_n² = 𝔡₂ + 8 K/c_n` (so `R_n ≥ √𝔡₂` and `8 K/c_n ≤ R_n²`). -/
noncomputable def RnSm (cn : ℝ) : ℝ := Real.sqrt (S.d2 + 8 * Knode / cn)

/-- The node (and validation) constants at the exponent `c_n`. -/
noncomputable def knSm (cn : ℝ) : DirKLNodeConsts where
  p := S.L1
  c := cn
  K := Knode
  R := RnSm cn
  κp := S.X.κp
  cCov := S.X.cCov

/-- `R_n² ≥ 𝔡₂`, `R_n² ≥ 8K/c_n`. -/
lemma RnSm_sq {cn : ℝ} (hcn : 0 < cn) : RnSm cn ^ 2 = S.d2 + 8 * Knode / cn := by
  unfold RnSm
  rw [Real.sq_sqrt]
  have := S.d2_pos
  have := Knode_nonneg
  positivity

lemma RnSm_ge_sqrt_d2 {cn : ℝ} (hcn : 0 < cn) : Real.sqrt S.d2 ≤ RnSm cn := by
  unfold RnSm
  apply Real.sqrt_le_sqrt
  have := Knode_nonneg
  have : 0 ≤ 8 * Knode / cn := by positivity
  linarith

/-- A generalization of `aKR`: `a_h 𝔏₁ M K ≤ 1/8` for `0 ≤ M ≤ 10¹⁵`. -/
lemma aKR_gen {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 1e15) : S.prec hc0 * S.L1 * (M * Knode) ≤ 1 / 8 := by
  have hK := Knode_le
  have haC := aC
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hd1 := S.d1_pos
  have hM0' := S.L2_pos
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have h48 : S.L1 ^ 48 ≤ S.L2 ^ 6 := by
    calc S.L1 ^ 48 = (S.L1 ^ 8) ^ 6 := by ring
      _ ≤ S.L2 ^ 6 := pow_le_pow_left₀ (by positivity) h8 6
  have h41 : (104:ℝ) ^ 41 ≤ S.L1 ^ 41 := pow_le_pow_left₀ (by norm_num) hx 41
  have hpos : 0 < S.prec hc0 * S.L1 := mul_pos (S.prec_pos hc0) S.L1_pos
  have e1 : S.prec hc0 * S.L1 * (M * Knode) ≤ S.prec hc0 * S.L1 * (M * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hpos.le
    exact mul_le_mul_of_nonneg_left hK hM0
  have e2 : S.prec hc0 * S.L1 * (M * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) =
      S.c.ca * (1000 * M * S.L1 * (S.J : ℝ) ^ 3) / S.L2 ^ 6 := by
    rw [haC]
    have hd2 : S.d2 = S.L2 * S.d1 := rfl
    rw [hd2]
    field_simp
  rw [e2] at e1
  refine e1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e3 : S.c.ca * (1000 * M * S.L1 * (S.J : ℝ) ^ 3) ≤ 1000 * M * S.L1 * (2 * S.L1 ^ 2) ^ 3 := by
    have : S.c.ca * (1000 * M * S.L1 * (S.J : ℝ) ^ 3) ≤ 1 * (1000 * M * S.L1 * (S.J : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 1000 * M * S.L1 * (S.J : ℝ) ^ 3 ≤ 1000 * M * S.L1 * (2 * S.L1 ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hJ3 (by positivity)
    linarith
  calc S.c.ca * (1000 * M * S.L1 * (S.J : ℝ) ^ 3) ≤ 1000 * M * S.L1 * (2 * S.L1 ^ 2) ^ 3 := e3
    _ = 8000 * M * S.L1 ^ 7 := by ring
    _ ≤ 8000 * 1e15 * S.L1 ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ ≤ 1 / 8 * S.L1 ^ 48 := by
        have : S.L1 ^ 48 = S.L1 ^ 7 * S.L1 ^ 41 := by ring
        rw [this]
        have h7 : 0 ≤ S.L1 ^ 7 := by positivity
        have : (8000 * 1e15 : ℝ) ≤ 1 / 8 * 104 ^ 41 := by norm_num
        nlinarith
    _ ≤ 1 / 8 * S.L2 ^ 6 := by linarith

lemma aL1d2_small : S.prec hc0 * S.L1 * S.d2 ≤ 1 / 8 := by
  have h1 := aY
  have h2 := SchedGuards.aL1d2_le_Y S hc0
  have hL2h := L2_huge
  have hL2 := S.L2_pos
  have : 1 / (768 * S.L2) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

/-- **The node guards at `c_n`.** -/
theorem gn_guards_sm {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) : DirKLNodeGuards Pc (knSm cn) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hK0 := Knode_nonneg
  refine ⟨S.prec_pos hc0, (show (2:ℝ) ≤ S.L1 by linarith [S.L1_ge]), hcn0, Knode_ge_one,
    Real.sqrt_nonneg _, ?_, ?_, S.X.κp_gt⟩
  · show S.prec hc0 * S.L1 * RnSm cn ^ 2 ≤ 1 / 4
    rw [RnSm_sq hcn0]
    have h1 := aL1d2_small
    have hM : 8 / cn ≤ 1e15 := by
      rw [div_le_iff₀ hcn0]; nlinarith
    have h2 := aKR_gen (M := 8 / cn) (by positivity) hM
    have e : S.prec hc0 * S.L1 * (S.d2 + 8 * Knode / cn) = S.prec hc0 * S.L1 * S.d2 + S.prec hc0 * S.L1 * (8 / cn * Knode) := by
      field_simp
    rw [e]; linarith
  · show 8 * Knode / cn ≤ RnSm cn ^ 2
    rw [RnSm_sq hcn0]
    have := S.d2_pos
    linarith

/-- The node bound is at most `ε_n` at every `c_n ∈ [10⁻⁹, 1/2880]` (`hεnB_gen` with `1/2880` replaced by `c_n`). -/
lemma hεnB_sm (kn : DirKLNodeConsts) {cn : ℝ} (hp : kn.p = S.L1) (hc : kn.c = cn) (hκ : kn.κp = S.X.κp)
    (hC : kn.cCov = S.X.cCov) (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    dirKLNodeBoundAt Pc kn (632 * (12 * S.tol hc0)) ≤ S.epsN hc0 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hx := S.L1_ge
  have hk := hκp_le
  have hM := hM_big
  have ht1 : (1:ℝ) ≤ S.tol hc0 := S.sched.retainedCal_one_le_tolerance (le_refl S.hC)
  have hsa : Real.sqrt (S.prec hc0) * S.tol hc0 = S.E hc0 / S.L2 :=
    S.sched.retainedCal_sqrt_precision_mul_tolerance hc0
  have hE0 : 0 ≤ S.E hc0 := S.sched.retainedCal_E_nonneg hc0
  have hL2 := S.L2_pos
  have hepsN : S.epsN hc0 = S.E hc0 := by
    show S.A.Kest * S.E hc0 = S.E hc0
    show (1:ℝ) * S.E hc0 = S.E hc0
    ring
  have ha0 := S.prec_pos hc0
  have hκ0 : 0 < S.X.κp := by linarith [S.X.κp_gt]
  have hsq0 : 0 ≤ Real.sqrt (S.prec hc0) := Real.sqrt_nonneg _
  have hEeq : S.E hc0 = S.L2 * (Real.sqrt (S.prec hc0) * S.tol hc0) := by rw [hsa]; field_simp
  have hcC1 : S.X.cCov ≤ 1 := by linarith [S.X.cCov_le, S.X.κ_le]
  have hcC0 := S.X.cCov_pos
  unfold dirKLNodeBoundAt Tests.approxMomProbeOffset Tests.approxMomProbeSlope
  rw [hp, hc, hκ, hC, hepsN, hEeq]
  have hNn0 : 0 ≤ 32 * (1 + 1 / cn) := by positivity
  have hNn : 32 * (1 + 1 / cn) ≤ 3.3e10 := by
    have h1 : 1 / cn ≤ 10 ^ 9 := by
      rw [div_le_iff₀ hcn0]
      have : (1 : ℝ) / 10 ^ 9 ≤ cn := hcn
      nlinarith
    nlinarith
  show S.X.κp * (32 * (1 + 1 / cn) * Real.sqrt (S.prec hc0 * S.L1)) * Real.exp (-cn * kn.R ^ 2 / 8) +
      S.X.cCov * Real.sqrt (S.prec hc0) * S.tol hc0 +
      S.X.κp * (32 * (1 + 1 / cn) * Real.sqrt (S.prec hc0 * S.L1)) * (632 * (12 * S.tol hc0)) ≤ _
  have hexp : Real.exp (-cn * kn.R ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ cn * kn.R ^ 2 := by positivity
    linarith
  have hsx : Real.sqrt (S.prec hc0 * S.L1) ≤ Real.sqrt (S.prec hc0) * S.L1 := by
    rw [Real.sqrt_mul ha0.le]
    have : Real.sqrt S.L1 ≤ S.L1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_left this hsq0
  set sa := Real.sqrt (S.prec hc0) with hsa_def
  set t := S.tol hc0 with ht_def
  set x := S.L1 with hx_def
  set Nn := 32 * (1 + 1 / cn) with hNn_def
  set s0 := Real.sqrt (S.prec hc0 * x) with hs0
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

/-- The `Knode` constant dominates the `ϑ`-budget of the computed hull at every exponent `ϑ ∈ [0, 1/32]`. -/
lemma hKn_sm {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 1 / 32) :
    3 * ((2 * ϑ / 15) * (1 / 2 * S.Ec hc0 ^ 2) + Real.log 4 +
      SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget ϑ (12 * S.tol hc0) (16 * S.d1) (coarseTrajectoryQ (NN + 1) S.L2)
        (coarseTrajectoryDelta (NN + 1) S.L2 hc0 (S.tol hc0) S.X.Cstar) (S.Ec hc0)) +
      (S.Ec hc0 + 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0) ^ 2 ≤ (knSm (1 / 936000)).K := by
  show _ ≤ Knode
  unfold Knode SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget retainedTrajCCBudget
  have h := sq_nonneg (S.Ec hc0)
  nlinarith

section Shift

lemma log_four_div_le {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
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

/-- `Rs² = (2/c_n)(K + 1 + log (4/c_n))`. -/
noncomputable def RsSm (cn : ℝ) : ℝ := Real.sqrt (2 / cn * (Knode + 1 + Real.log (4 / cn)))

lemma RsSm_sq {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    RsSm cn ^ 2 = 2 / cn * (Knode + 1 + Real.log (4 / cn)) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hl := log_four_div_le hcn hcn1
  have hK := Knode_nonneg
  unfold RsSm
  rw [Real.sq_sqrt]
  exact mul_nonneg (by positivity) (by linarith [hl.1])

lemma hKR_sm {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) : Knode ≤ RsSm cn ^ 2 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  rw [RsSm_sq hcn hcn1]
  have := log_four_div_le hcn hcn1
  have hK := Knode_nonneg
  have h2 : 1 ≤ 2 / cn := by rw [le_div_iff₀ hcn0]; linarith
  nlinarith

lemma hrad_sm {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    (knSm cn).K + 1 + Real.log (4 / (knSm cn).c) ≤ (knSm cn).c * RsSm cn ^ 2 / 2 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  rw [RsSm_sq hcn hcn1]
  show Knode + 1 + Real.log (4 / cn) ≤ cn * (2 / cn * (Knode + 1 + Real.log (4 / cn))) / 2
  apply le_of_eq
  field_simp

lemma hDq_sm {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) :
    (56 / 3 * hc0 * S.epsN hc0) ^ 2 / (knSm cn).c ≤ 1 := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hye := yE2
  have hM := hM16
  have hd1 := S.d1_pos
  have hca := S.c.ca_lt_tenth
  have hL2h := L2_huge
  show (56 / 3 * hc0 * S.epsN hc0) ^ 2 / cn ≤ 1
  have e1 : (56 / 3 * hc0 * S.epsN hc0) ^ 2 = (56 / 3) ^ 2 * (hc0 * S.epsN hc0) ^ 2 := by ring
  rw [e1, hye]
  have h1 : S.c.ca / (S.d1 * S.L2 ^ 14) ≤ 1 / S.L2 ^ 14 := by
    have hd1' : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos S.L2_pos 14]
  have h2 : 1 / S.L2 ^ 14 ≤ 1 / 1e100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 14 := pow_ge_self S.L2 (by linarith) 14 (by norm_num)
    linarith
  rw [div_le_one hcn0]
  have h3 : (56 / 3 : ℝ) ^ 2 * (S.c.ca / (S.d1 * S.L2 ^ 14)) ≤ (56 / 3) ^ 2 * (1 / 1e100) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have h4 : (56 / 3 : ℝ) ^ 2 * (1 / 1e100) ≤ 1 / 10 ^ 9 := by norm_num
  linarith

lemma hD_sm {cn : ℝ} (hcn : 1 / 10 ^ 9 ≤ cn) (hcn1 : cn ≤ 1 / 2880) :
    56 / 3 * hc0 * S.epsN hc0 * RsSm cn ≤ min (Real.log 2) (eulerTiltCommonRadius (knSm cn).c) := by
  have hcn0 : 0 < cn := lt_of_lt_of_le (by norm_num) hcn
  have hM := hM16
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hK := Knode_le
  have hK0 := Knode_nonneg
  have hye := yE2
  have hlg := log_four_div_le hcn hcn1
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have hJ1 : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; linarith
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hL2h := L2_huge
  have hz0 : 0 ≤ 56 / 3 * hc0 * S.epsN hc0 * RsSm cn := by
    have := S.sched.hC_pos; have := S.epsN_nonneg hc0; unfold RsSm; positivity
  have hP : (1:ℝ) ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h2 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h6 : S.L1 ^ 6 ≤ S.L2 := by
    have : S.L1 ^ 6 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have h7 : (S.J : ℝ) ^ 3 ≤ 8 * S.L2 := by nlinarith
  have hinvc : 2 / cn ≤ 2e9 := by
    rw [div_le_iff₀ hcn0]
    have : (1 : ℝ) / 10 ^ 9 ≤ cn := hcn
    nlinarith
  -- the square of the left side
  have hz2 : (56 / 3 * hc0 * S.epsN hc0 * RsSm cn) ^ 2 ≤ 1e-60 := by
    have e1 : (56 / 3 * hc0 * S.epsN hc0 * RsSm cn) ^ 2 = (56 / 3) ^ 2 * (hc0 * S.epsN hc0) ^ 2 * RsSm cn ^ 2 := by ring
    rw [e1, hye, RsSm_sq hcn hcn1]
    have hKb : Knode + 1 + Real.log (4 / cn) ≤ 1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) := by nlinarith
    have hKb0 : 0 ≤ Knode + 1 + Real.log (4 / cn) := by linarith
    have e2 : (56 / 3) ^ 2 * (S.c.ca / (S.d1 * S.L2 ^ 14)) * (2 / cn * (Knode + 1 + Real.log (4 / cn))) ≤
        (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) * (2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) := by
      have hq : 0 ≤ 1 / (S.d1 * S.L2 ^ 14) := by positivity
      have h5 : (56 / 3) ^ 2 * (S.c.ca / (S.d1 * S.L2 ^ 14)) ≤ (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div S.c.ca]
        have : S.c.ca * (1 / (S.d1 * S.L2 ^ 14)) ≤ 1 * (1 / (S.d1 * S.L2 ^ 14)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq
        linarith [div_eq_mul_one_div S.c.ca (S.d1 * S.L2 ^ 14)]
      have h5' : 2 / cn * (Knode + 1 + Real.log (4 / cn)) ≤ 2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) :=
        mul_le_mul hinvc hKb hKb0 (by norm_num)
      exact mul_le_mul h5 h5' (by positivity) (by positivity)
    refine e2.trans ?_
    have e3 : (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) * (2e9 * (1024 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) =
        (56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 / S.L2 ^ 12 := by
      field_simp
    rw [e3, div_le_iff₀ (by positivity)]
    have h12 : S.L2 ≤ S.L2 ^ 12 := pow_ge_self S.L2 (by linarith) 12 (by norm_num)
    have hJ3' : 0 ≤ (S.J : ℝ) ^ 3 := by positivity
    calc (56 / 3) ^ 2 * 2e9 * 1024 * (S.J : ℝ) ^ 3 ≤ (56 / 3) ^ 2 * 2e9 * 1024 * (8 * S.L2) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1e-60 * S.L2 ^ 12 := by
          have : (1e-60 : ℝ) * S.L2 ^ 12 ≥ 1e-60 * S.L2 ^ 2 := by
            have : S.L2 ^ 2 ≤ S.L2 ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
            nlinarith
          have h13 : (10 : ℝ) ^ 100 * S.L2 ≤ S.L2 ^ 2 := by nlinarith
          nlinarith
  have hv : 56 / 3 * hc0 * S.epsN hc0 * RsSm cn ≤ 1e-30 := by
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

end Shift

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
