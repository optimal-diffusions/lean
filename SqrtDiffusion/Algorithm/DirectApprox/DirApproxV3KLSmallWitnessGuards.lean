import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpWitness
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRetuneLoc
import SqrtDiffusion.Parameters.DirApproxV3KLRetuneCoef
import SqrtDiffusion.Parameters.DirApproxV3KLSmallWitnessCal

/-! # Witness at a small exponent: the side family and its guards at the exponent `c ∈ [10⁻⁶, 1/32]`

`docs/implementation/T5-v3-small-witness.md`, Section 2, item B.  The committed witness has the side family `kS` with `cf = 1/32` and the guards
`kS_guards : DirKLMomGuards … kS (1/32) (16 d₁)`.  Here `kSm c = {kS with cf := c}` and the guards `DirKLMomGuards … (kSm c) c (16 d₁)` are proved for every
`c ∈ [10⁻⁶, 1/32]` at the schedule `S` (the committed calibrated schedule `S2`) and `h = hc0 = S.hC`.  The coefficient `C_c = conditioningRadiusCoefficient c 1 1`
satisfies `4/(3c) ≤ C_c ≤ 560/c² ≤ 5.6·10¹⁴` (`DirApproxV3KLRetuneCoef`); every `c`-dependent field has a margin of at least `10⁶⁰` (powers of `𝔏₂ ≥ 𝔏₁⁸ ≥ 10⁴³²`). -/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

/-- The side family of the committed witness with the forward-point exponent `c` (level `16 d₁`). -/
noncomputable def kSm (c : ℝ) : DirKLConsts := { kS with cf := c }

lemma L2_huge : (10 : ℝ) ^ 100 ≤ S.L2 := by
  have h1 : (10 : ℝ) ^ 54 ≤ S.L1 := S.ten_pow_54_le_L1
  have h2 := S.L1_pow_eight_le_L2
  have h3 : ((10 : ℝ) ^ 54) ^ 8 ≤ S.L1 ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
  have h4 : (10 : ℝ) ^ 100 ≤ ((10 : ℝ) ^ 54) ^ 8 := by norm_num
  linarith

lemma aY : S.prec hc0 * S.L1 ^ 2 * S.d2 ≤ 1 / (768 * S.L2) := by
  have hY := S.Y_le (h := hc0) le_rfl (K := 12) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have hθ : S.A.θ ≤ 1 / 64 := S.theta_le_max.trans S.thetaMax_le_sixtyfourth
  have hL2 := S.L2_pos
  have h1 : S.A.θ / S.L2 ≤ (1 / 64) / S.L2 := div_le_div_of_nonneg_right hθ hL2.le
  have h2 : 12 * (S.prec hc0 * S.L1 ^ 2 * S.d2) ≤ (1 / 64) / S.L2 := hY.trans h1
  have e : (1 / 64 : ℝ) / S.L2 = 12 * (1 / (768 * S.L2)) := by field_simp; norm_num
  rw [e] at h2
  linarith

/-- The `c`-dependent coefficient and its two-sided bounds. -/
lemma coef_bounds {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    4 / (3 * c) ≤ conditioningRadiusCoefficient c 1 1 ∧ conditioningRadiusCoefficient c 1 1 ≤ 560 / c ^ 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  exact ⟨conditioningRadiusCoefficient_ge hc0, conditioningRadiusCoefficient_le hc0 (by linarith) (by norm_num)⟩

lemma coef_le_big {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    conditioningRadiusCoefficient c 1 1 ≤ 5.6e14 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  refine (coef_bounds hc hc1).2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 10 ^ 6 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  nlinarith

lemma coef_ge_one {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    1 ≤ conditioningRadiusCoefficient c 1 1 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  refine le_trans ?_ (coef_bounds hc hc1).1
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The `ρ`-estimate at a general exponent `c`: `offset + slope·9κL ≤ (10 N + 1) κ_p √p (√a L)` with `N = 32 (1 + 1/c)`. -/
theorem rho_aux_gen {a p L κp κ cC R c : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) (hL : 1 ≤ L) (hκp : 1 ≤ κp)
    (hκ : κ ≤ 1) (hcC : cC ≤ 1) (hc : 0 < c) :
    Tests.approxMomProbeOffset a p c R cC L κp + Tests.approxMomProbeSlope a p c κp * (9 * (κ * L)) ≤
      (10 * (32 * (1 + 1 / c)) + 1) * κp * Real.sqrt p * (Real.sqrt a * L) := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hq0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hq1 : 1 ≤ Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hp
  have hN0 : 0 ≤ 32 * (1 + 1 / c) := by positivity
  have hsl : Tests.approxMomProbeSlope a p c κp = (32 * (1 + 1 / c)) * κp * (Real.sqrt a * Real.sqrt p) := by
    unfold Tests.approxMomProbeSlope
    rw [Real.sqrt_mul ha]
    ring
  have hexp : Real.exp (-c * R ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ R ^ 2 := by positivity
    have h8 : 0 ≤ c * R ^ 2 := by positivity
    linarith
  have hu : 0 ≤ Real.sqrt a * L := by positivity
  have hκpp : 0 ≤ (32 * (1 + 1 / c)) * κp := by positivity
  have hs0 : 0 ≤ Real.sqrt a * Real.sqrt p := by positivity
  unfold Tests.approxMomProbeOffset
  rw [hsl]
  have t1 : (32 * (1 + 1 / c)) * κp * (Real.sqrt a * Real.sqrt p) * Real.exp (-c * R ^ 2 / 8) ≤
      (32 * (1 + 1 / c)) * κp * (Real.sqrt a * Real.sqrt p) := by
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hκpp hs0)
    linarith
  have h1 : Real.sqrt a * Real.sqrt p ≤ Real.sqrt p * (Real.sqrt a * L) := by
    calc Real.sqrt a * Real.sqrt p = Real.sqrt p * Real.sqrt a := by ring
      _ ≤ Real.sqrt p * (Real.sqrt a * L) := mul_le_mul_of_nonneg_left (by nlinarith) hq0
  have t2 : (32 * (1 + 1 / c)) * κp * (Real.sqrt a * Real.sqrt p) * (9 * (κ * L)) ≤
      (32 * (1 + 1 / c)) * κp * (9 * (Real.sqrt p * (Real.sqrt a * L))) := by
    have h3 : Real.sqrt a * Real.sqrt p * (9 * (κ * L)) = (9 * κ * Real.sqrt p) * (Real.sqrt a * L) := by ring
    have h4 : (9 * κ * Real.sqrt p) * (Real.sqrt a * L) ≤ 9 * (Real.sqrt p * (Real.sqrt a * L)) := by
      have : 9 * κ * Real.sqrt p ≤ 9 * Real.sqrt p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hu]
    have := mul_le_mul_of_nonneg_left (h3.le.trans h4) hκpp
    linarith
  have t3 : cC * Real.sqrt a * L ≤ 1 * (Real.sqrt a * L) := by nlinarith
  have t1' : (32 * (1 + 1 / c)) * κp * (Real.sqrt a * Real.sqrt p) ≤
      (32 * (1 + 1 / c)) * κp * (Real.sqrt p * (Real.sqrt a * L)) :=
    mul_le_mul_of_nonneg_left h1 hκpp
  have t4 : Real.sqrt a * L ≤ κp * Real.sqrt p * (Real.sqrt a * L) := by
    have : 1 ≤ κp * Real.sqrt p := by nlinarith
    nlinarith
  nlinarith

/-- **The guards of the side family at the exponent `c`** (`c ∈ [10⁻⁶, 1/32]`, level `16 d₁`, `h = hc0`). -/
theorem momGuardsSm {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    DirKLMomGuards (schedParams S hc0) (kSm c) c (16 * S.d1) := by
  have hc0' : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have G := kS_guards
  have hL2 := S.L2_pos
  have hL2h := L2_huge
  have hap := S.prec_pos hc0
  have hd := S.d2_pos
  have hd1 := S.d1_pos
  have hL1 := S.one_lt_L1
  have hL104 := S.L1_ge
  have hd2eq : S.d2 = S.L2 * S.d1 := rfl
  have hsd : Real.sqrt S.d2 ^ 2 = S.d2 := Real.sq_sqrt hd.le
  have hCc1 := coef_ge_one hc hc1
  have hCcb := coef_le_big hc hc1
  have haY := aY
  have hY0 : 0 ≤ S.prec hc0 * S.L1 ^ 2 * S.d2 := by positivity
  have hL1d2 := SchedGuards.L1_le_d2 S
  have htol1 : (1 : ℝ) ≤ S.tol hc0 := S.sched.retainedCal_one_le_tolerance (le_refl S.hC)
  refine
    { hJ := G.hJ, ha := G.ha, hp := G.hp, hc := hc0', hrate := G.hrate, hD := G.hD, hK1 := G.hK1,
      hKD := G.hKD, hprec := ?_, hB := G.hB, hfloor := G.hfloor, hR := G.hR, hlikelihood := G.hlikelihood,
      hcut := ?_, hκp := G.hκp, hRrad := ?_, hL := G.hL, hCov := G.hCov, hκ := G.hκ, hθ := ?_,
      hE := G.hE, hρ := ?_ }
  · -- hprec
    show S.prec hc0 * S.L1 ^ 2 * (12 * S.d2) ≤
      conditioningPrecisionThreshold c (conditioningRadiusCoefficient c 1 1)
    have hge := (coef_bounds hc hc1).1
    have hth := conditioningPrecisionThreshold_ge hc0' (by linarith) hge
    have hle := (coef_bounds hc hc1).2
    have hc2 : (1 / 10 ^ 6 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    have h128 : 128 * conditioningRadiusCoefficient c 1 1 ≤ 71680 / c ^ 2 := by
      have : 128 * (560 / c ^ 2) = 71680 / c ^ 2 := by field_simp; norm_num
      rw [← this]; linarith
    have hq : (1 : ℝ) / 10 ^ 17 ≤ 1 / (128 * conditioningRadiusCoefficient c 1 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      refine h128.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hq2 : (1 / 10 ^ 17 : ℝ) ^ 2 ≤ (1 / (128 * conditioningRadiusCoefficient c 1 1)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq 2
    have hY : S.prec hc0 * S.L1 ^ 2 * (12 * S.d2) ≤ 1 / 10 ^ 34 := by
      have e : S.prec hc0 * S.L1 ^ 2 * (12 * S.d2) = 12 * (S.prec hc0 * S.L1 ^ 2 * S.d2) := by ring
      rw [e]
      have h5 : 12 * (S.prec hc0 * S.L1 ^ 2 * S.d2) ≤ 12 * (1 / (768 * S.L2)) := by linarith
      refine h5.trans ?_
      rw [show 12 * (1 / (768 * S.L2)) = 1 / (64 * S.L2) by field_simp; norm_num]
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    calc _ ≤ (1 : ℝ) / 10 ^ 34 := hY
      _ ≤ (1 / 10 ^ 17 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := hq2.trans hth
  · -- hcut
    show 8 * (16 * S.d1) / c ≤ Real.sqrt S.d2 ^ 2
    rw [hsd, hd2eq, div_le_iff₀ hc0']
    have h1 : (1 : ℝ) / 10 ^ 6 ≤ c := hc
    have h2 : 128 * S.d1 ≤ 128 * S.d1 * (10 ^ 6 * c) := by
      have : 1 ≤ 10 ^ 6 * c := by nlinarith
      nlinarith
    have h3 : 128 * (10 ^ 6 : ℝ) ≤ S.L2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hd1.le]
  · -- hRrad
    show Real.sqrt S.d2 ≤ Real.sqrt (conditioningCoarseRadiusSq (conditioningRadiusCoefficient c 1 1) (12 * S.d2) S.L1)
    apply Real.sqrt_le_sqrt
    unfold conditioningCoarseRadiusSq
    nlinarith
  · -- hθ
    show Tests.covarianceTestThetaA (S.prec hc0) S.L1 c 1 1 (12 * S.d2) 3 ≤ 1 / 8
    unfold Tests.covarianceTestThetaA conditioningCoarseComparisonRadius
    set Cc := conditioningRadiusCoefficient c 1 1 with hCcdef
    have hCc0 : 0 ≤ Cc := by linarith
    have hr2 : Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1)) ^ 2 = Cc * 4 * (12 * S.d2 + S.L1) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hsqa : Real.sqrt (S.prec hc0) ^ 2 = S.prec hc0 := Real.sq_sqrt hap.le
    have h0 : 0 ≤ 144 * Real.sqrt (S.prec hc0) * S.L1 * Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1)) := by positivity
    apply le_of_sq_le_sq _ (by norm_num)
    have e : (144 * Real.sqrt (S.prec hc0) * S.L1 * Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1))) ^ 2 =
        20736 * (S.prec hc0 * S.L1 ^ 2) * (Cc * 4 * (12 * S.d2 + S.L1)) := by
      rw [mul_pow, mul_pow, mul_pow, hr2, hsqa]; ring
    rw [e]
    have h3 : 0 ≤ S.prec hc0 * S.L1 ^ 2 := by positivity
    have h4 : Cc * 4 * (12 * S.d2 + S.L1) ≤ 5.6e14 * 4 * (13 * S.d2) := by
      have : Cc * 4 ≤ 5.6e14 * 4 := by linarith
      calc Cc * 4 * (12 * S.d2 + S.L1) ≤ (5.6e14 * 4) * (12 * S.d2 + S.L1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (5.6e14 * 4) * (13 * S.d2) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have h5 : 20736 * (S.prec hc0 * S.L1 ^ 2) * (Cc * 4 * (12 * S.d2 + S.L1)) ≤
        20736 * (S.prec hc0 * S.L1 ^ 2) * (5.6e14 * 4 * (13 * S.d2)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 20736 * (S.prec hc0 * S.L1 ^ 2) * (5.6e14 * 4 * (13 * S.d2)) =
        (20736 * 5.6e14 * 4 * 13) * (S.prec hc0 * S.L1 ^ 2 * S.d2) := by ring
    have h7 : (20736 * 5.6e14 * 4 * 13) * (S.prec hc0 * S.L1 ^ 2 * S.d2) ≤
        (20736 * 5.6e14 * 4 * 13) * (1 / (768 * S.L2)) := mul_le_mul_of_nonneg_left haY (by norm_num)
    have h8 : (20736 * 5.6e14 * 4 * 13) * (1 / (768 * S.L2)) ≤ (1 / 8) ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- hρ
    show (Tests.approxMomProbeOffset (S.prec hc0) S.L1 c (Real.sqrt S.d2) S.X.cCov (S.tol hc0) S.X.κp +
      Tests.approxMomProbeSlope (S.prec hc0) S.L1 c S.X.κp * (9 * S.X.κ * S.tol hc0)) ^ 2 ≤
        S.X.κ * S.tol hc0 / 8
    rw [show 9 * S.X.κ * S.tol hc0 = 9 * (S.X.κ * S.tol hc0) by ring]
    have haux := rho_aux_gen (a := S.prec hc0) (p := S.L1) (L := S.tol hc0) (κp := S.X.κp) (κ := S.X.κ)
      (cC := S.X.cCov) (R := Real.sqrt S.d2) (c := c) hap.le hL1.le htol1 S.X.κp_gt.le
      (by linarith [S.X.κ_le]) (by linarith [S.X.cCov_le, S.X.κ_le]) hc0'
    have hκp := S.X.κp_gt
    have hN : 10 * (32 * (1 + 1 / c)) + 1 ≤ 3.3e8 := by
      have h1 : 1 / c ≤ 10 ^ 6 := by
        rw [div_le_iff₀ hc0']
        have : (1 : ℝ) / 10 ^ 6 ≤ c := hc
        nlinarith
      nlinarith
    have hT0 : 0 ≤ Tests.approxMomProbeOffset (S.prec hc0) S.L1 c (Real.sqrt S.d2) S.X.cCov (S.tol hc0) S.X.κp +
        Tests.approxMomProbeSlope (S.prec hc0) S.L1 c S.X.κp * (9 * (S.X.κ * S.tol hc0)) := by
      have h1 := Tests.approxMomProbeOffset_nonneg (S.prec hc0) S.L1 c (Real.sqrt S.d2) S.X.cCov
        (S.tol hc0) S.X.κp hc0'.le (by linarith) S.X.cCov_pos.le (by linarith)
      have h2 := Tests.approxMomProbeSlope_nonneg (S.prec hc0) S.L1 c S.X.κp hc0'.le (by linarith)
      have := S.X.κ_pos
      have : 0 ≤ Tests.approxMomProbeSlope (S.prec hc0) S.L1 c S.X.κp * (9 * (S.X.κ * S.tol hc0)) := by
        have := S.tol_pos hc0
        positivity
      linarith
    have hsq2 := pow_le_pow_left₀ hT0 haux 2
    have hp0 : 0 ≤ S.L1 := by linarith
    have hw2 : (Real.sqrt (S.prec hc0) * S.tol hc0) ^ 2 = S.prec hc0 * S.tol hc0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hap.le]
    have hsp : Real.sqrt S.L1 ^ 2 = S.L1 := Real.sq_sqrt hp0
    set Kc := 10 * (32 * (1 + 1 / c)) + 1 with hKcdef
    have hKc0 : 0 ≤ Kc := by positivity
    have hb : (Kc * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec hc0) * S.tol hc0)) ^ 2 =
        (Kc * S.X.κp) ^ 2 * S.L1 * (S.prec hc0 * S.tol hc0 ^ 2) := by
      rw [mul_pow, mul_pow, hw2, hsp]
    have hK : 8 * (3.3e8 * S.X.κp) ^ 2 / S.X.κ ≤ S.L1 := S.K_le_L1 (le_dirApproxKlMin' (n := 3) (by norm_num) (by
      have hM := dirApproxM_ge S.X
      have h1 := hM.1
      have hκp' : S.X.κp ≤ dirApproxM S.X := hM.2.1
      have hκi : 1 / S.X.κ ≤ dirApproxM S.X := hM.2.2.2.1
      have hκ := S.X.κ_pos
      have e : 8 * (3.3e8 * S.X.κp) ^ 2 / S.X.κ = 8 * 3.3e8 ^ 2 * S.X.κp ^ 2 * (1 / S.X.κ) := by
        field_simp
      rw [e]
      have h2 : S.X.κp ^ 2 ≤ dirApproxM S.X ^ 2 := pow_le_pow_left₀ (by linarith) hκp' 2
      have h3 : S.X.κp ^ 2 * (1 / S.X.κ) ≤ dirApproxM S.X ^ 2 * dirApproxM S.X :=
        mul_le_mul h2 hκi (by positivity) (by positivity)
      have h4 : (0 : ℝ) ≤ dirApproxM S.X ^ 3 := by positivity
      nlinarith))
    have hκ := S.X.κ_pos
    have haL := S.aL_sq_le (h := hc0)
    have hL5 : S.L2 ≤ S.L2 ^ 5 := by
      have : 1 ≤ S.L2 := S.L2_ge_one
      nlinarith [pow_le_pow_right₀ this (show 1 ≤ 5 by norm_num)]
    have hsq := S.L1_sq_le_L2
    have hKcb : (Kc * S.X.κp) ^ 2 ≤ (3.3e8 * S.X.κp) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right hN (by linarith)
    have hc' : (Kc * S.X.κp) ^ 2 * S.L1 ≤ S.X.κ * S.L2 ^ 5 / 8 := by
      have e : (3.3e8 * S.X.κp) ^ 2 = (8 * (3.3e8 * S.X.κp) ^ 2 / S.X.κ) * S.X.κ / 8 := by
        field_simp
      have h1 : (Kc * S.X.κp) ^ 2 * S.L1 ≤ (8 * (3.3e8 * S.X.κp) ^ 2 / S.X.κ) * S.X.κ / 8 * S.L1 := by
        rw [← e]; exact mul_le_mul_of_nonneg_right hKcb hp0
      have h2 : (8 * (3.3e8 * S.X.κp) ^ 2 / S.X.κ) * S.X.κ / 8 * S.L1 ≤ S.L1 * S.X.κ / 8 * S.L1 := by
        have := mul_le_mul_of_nonneg_right hK hκ.le
        have := mul_le_mul_of_nonneg_right this hp0
        nlinarith
      have h3 : S.L1 * S.X.κ / 8 * S.L1 ≤ S.X.κ * S.L2 / 8 := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ S.X.κ / 8)
        nlinarith
      have h4 : S.X.κ * S.L2 / 8 ≤ S.X.κ * S.L2 ^ 5 / 8 := by nlinarith
      linarith
    have hL2p : 0 < S.L2 ^ 5 := by positivity
    have htl := S.tol_pos hc0
    calc _ ≤ (Kc * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec hc0) * S.tol hc0)) ^ 2 := hsq2
      _ = (Kc * S.X.κp) ^ 2 * S.L1 * (S.prec hc0 * S.tol hc0 ^ 2) := hb
      _ ≤ (Kc * S.X.κp) ^ 2 * S.L1 * (S.tol hc0 / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_left haL (by positivity)
      _ ≤ (S.X.κ * S.L2 ^ 5 / 8) * (S.tol hc0 / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = S.X.κ * S.tol hc0 / 8 := by field_simp

/-- The guards of the committed witness at the starting exponent `(1/32, 16 d₁)`, re-stated for the family `kSm c`. -/
theorem kSm_guards_start (c : ℝ) : DirKLMomGuards (schedParams S hc0) (kSm c) (1 / 32) (16 * S.d1) := by
  have G := kS_guards
  exact
    { hJ := G.hJ, ha := G.ha, hp := G.hp, hc := G.hc, hrate := G.hrate, hD := G.hD, hK1 := G.hK1,
      hKD := G.hKD, hprec := G.hprec, hB := G.hB, hfloor := G.hfloor, hR := G.hR, hlikelihood := G.hlikelihood,
      hcut := G.hcut, hκp := G.hκp, hRrad := G.hRrad, hL := G.hL, hCov := G.hCov, hκ := G.hκ, hθ := G.hθ,
      hE := G.hE, hρ := G.hρ }

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
