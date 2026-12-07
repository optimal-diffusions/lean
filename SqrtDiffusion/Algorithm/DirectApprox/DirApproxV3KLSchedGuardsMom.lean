import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsNode

/-! # Scalar guards of the v3 KL assembly for a general schedule: the side family

`docs/implementation/T5-v3-sched-guards.md`.  For every `S : DirApproxSchedData`, every `h_f ≤ h ≤ h_c` and every exponent `c ∈ [10⁻⁶, 1/32]`:

* `kSide S c`: the side family (`p = 𝔏₁`, `C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `B = 3`, `R = √𝔡₂`, `c_s = 1/32`, `K_s = K_f = 16 d₁`, `c_f = c`);
* `kSide_guards_start`: its guards at the starting exponent `(1/32, 16 d₁)` (from `SchedGuards.momGuards`);
* `momGuardsSched`: its guards at the forward-point exponent `(c, 16 d₁)` (`DirKLMomGuards … (kSide S c) c (16 d₁)`).

General-schedule versions of `DirApproxV3KLSmallWitnessGuards` (`momGuardsSm`) and of the guards `kS_guards` of `DirApproxV3KLAsmWitness`. -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

/-- The side family with the forward-point exponent `c` (level `16 d₁`). -/
def kSide (S : DirApproxSchedData) (c : ℝ) : DirKLConsts where
  p := S.L1
  C₀ := 1
  rate := 1
  D := 12 * S.d2
  B := 3
  R := Real.sqrt S.d2
  κp := S.X.κp
  cCov := S.X.cCov
  cs := 1 / 32
  Ks := 16 * S.d1
  cf := c
  Kf := 16 * S.d1

theorem one_le_sqrt2 : (1:ℝ) ≤ Real.sqrt 2 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

/-- The `c`-dependent coefficient and its two-sided bounds. -/
theorem coef_bounds {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    4 / (3 * c) ≤ conditioningRadiusCoefficient c 1 1 ∧ conditioningRadiusCoefficient c 1 1 ≤ 560 / c ^ 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  exact ⟨conditioningRadiusCoefficient_ge hc0, conditioningRadiusCoefficient_le hc0 (by linarith) (by norm_num)⟩

theorem coef_le_big {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    conditioningRadiusCoefficient c 1 1 ≤ 5.6e14 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  refine (coef_bounds hc hc1).2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 10 ^ 6 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  nlinarith

theorem coef_ge_one {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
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


section Side

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include hlo hhi

/-- The guards at the starting exponent `(1/32, 16 d₁)`, for the family `kSide S c`. -/
theorem kSide_guards_start (c : ℝ) : DirKLMomGuards (schedParams S h) (kSide S c) (1 / 32) (16 * S.d1) := by
  have G := SchedGuards.momGuards S hhi
  refine
    { hJ := G.hJ, ha := G.ha, hp := G.hp, hc := by norm_num, hrate := G.hrate, hD := G.hD, hK1 := G.hK1,
      hKD := G.hKD, hprec := G.hprec, hB := G.hB, hfloor := G.hfloor, hR := G.hR, hlikelihood := G.hlikelihood,
      hcut := G.hcut, hκp := G.hκp, hRrad := G.hRrad, hL := G.hL, hCov := G.hCov, hκ := G.hκ, hθ := ?_,
      hE := ?_, hρ := G.hρ }
  · have : Tests.covarianceTestTheta (schedParams S h).a (kSide S c).p (1 / 32) (kSide S c).C₀ (kSide S c).rate
        (kSide S c).D (kSide S c).B ≤ 1 / 8 := G.hθ
    unfold Tests.covarianceTestTheta at this
    unfold Tests.covarianceTestThetaA
    have hp2 := G.hp
    have hR0 : 0 ≤ Posterior.conditioningCoarseComparisonRadius (1 / 32) (kSide S c).C₀ (kSide S c).rate (kSide S c).D (kSide S c).p (kSide S c).B :=
      Real.sqrt_nonneg _
    have hp : 0 ≤ Real.sqrt (schedParams S h).a * (kSide S c).p := by
      have hL1 := S.L1_pos
      exact mul_nonneg (Real.sqrt_nonneg _) hL1.le
    have h1 := mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ 144 * (Real.sqrt (schedParams S h).a * (kSide S c).p *
        Posterior.conditioningCoarseComparisonRadius (1 / 32) (kSide S c).C₀ (kSide S c).rate (kSide S c).D (kSide S c).p (kSide S c).B))
    nlinarith [h1]
  · have : Tests.covarianceTestAdditiveError (kSide S c).p (kSide S c).rate (kSide S c).cCov (schedParams S h).L ≤
        (schedParams S h).κmom * (schedParams S h).L / 4 := G.hE
    unfold Tests.covarianceTestAdditiveError at this
    unfold Tests.covarianceTestAdditiveErrorA
    have hL : 0 ≤ (schedParams S h).L := le_trans zero_le_one G.hL
    have he : 0 ≤ Real.exp (-(kSide S c).rate * (kSide S c).p) := (Real.exp_pos _).le
    have hc : 0 ≤ (kSide S c).cCov := G.hCov
    nlinarith [mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ 2 * Real.exp (-(kSide S c).rate * (kSide S c).p)),
      mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ (kSide S c).cCov * (schedParams S h).L)]

/-- **The guards of the side family at the exponent `c`** (`c ∈ [10⁻⁶, 1/32]`, level `16 d₁`, `h = h`). -/
theorem momGuardsSched {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) :
    DirKLMomGuards (schedParams S h) (kSide S c) c (16 * S.d1) := by
  have hc0' : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have G := kSide_guards_start hlo hhi c
  have hL2 := S.L2_pos
  have hL2h := L2_huge S
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hd1 := S.d1_pos
  have hL1 := S.one_lt_L1
  have hL104 := S.L1_ge
  have hd2eq : S.d2 = S.L2 * S.d1 := rfl
  have hsd : Real.sqrt S.d2 ^ 2 = S.d2 := Real.sq_sqrt hd.le
  have hCc1 := coef_ge_one hc hc1
  have hCcb := coef_le_big hc hc1
  have haY := aY_le hlo hhi
  have hY0 : 0 ≤ S.prec h * S.L1 ^ 2 * S.d2 := by positivity
  have hL1d2 := SchedGuards.L1_le_d2 S
  have htol1 : (1 : ℝ) ≤ S.tol h := tol_ge_one hlo hhi
  refine
    { hJ := G.hJ, ha := G.ha, hp := G.hp, hc := hc0', hrate := G.hrate, hD := G.hD, hK1 := G.hK1,
      hKD := G.hKD, hprec := ?_, hB := G.hB, hfloor := G.hfloor, hR := G.hR, hlikelihood := G.hlikelihood,
      hcut := ?_, hκp := G.hκp, hRrad := ?_, hL := G.hL, hCov := G.hCov, hκ := G.hκ, hθ := ?_,
      hE := G.hE, hρ := ?_ }
  · -- hprec
    show S.prec h * S.L1 ^ 2 * (12 * S.d2) ≤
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
    have hY : S.prec h * S.L1 ^ 2 * (12 * S.d2) ≤ 1 / 10 ^ 34 := by
      have e : S.prec h * S.L1 ^ 2 * (12 * S.d2) = 12 * (S.prec h * S.L1 ^ 2 * S.d2) := by ring
      rw [e]
      have h5 : 12 * (S.prec h * S.L1 ^ 2 * S.d2) ≤ 12 * (1 / (768 * S.L2)) := by linarith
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
    show Tests.covarianceTestThetaA (S.prec h) S.L1 c 1 1 (12 * S.d2) 3 ≤ 1 / 8
    unfold Tests.covarianceTestThetaA conditioningCoarseComparisonRadius
    set Cc := conditioningRadiusCoefficient c 1 1 with hCcdef
    have hCc0 : 0 ≤ Cc := by linarith
    have hr2 : Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1)) ^ 2 = Cc * 4 * (12 * S.d2 + S.L1) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hsqa : Real.sqrt (S.prec h) ^ 2 = S.prec h := Real.sq_sqrt hap.le
    have h0 : 0 ≤ 144 * Real.sqrt (S.prec h) * S.L1 * Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1)) := by positivity
    apply le_of_sq_le_sq _ (by norm_num)
    have e : (144 * Real.sqrt (S.prec h) * S.L1 * Real.sqrt (Cc * (1 + 3) * (12 * S.d2 + S.L1))) ^ 2 =
        20736 * (S.prec h * S.L1 ^ 2) * (Cc * 4 * (12 * S.d2 + S.L1)) := by
      rw [mul_pow, mul_pow, mul_pow, hr2, hsqa]; ring
    rw [e]
    have h3 : 0 ≤ S.prec h * S.L1 ^ 2 := by positivity
    have h4 : Cc * 4 * (12 * S.d2 + S.L1) ≤ 5.6e14 * 4 * (13 * S.d2) := by
      have : Cc * 4 ≤ 5.6e14 * 4 := by linarith
      calc Cc * 4 * (12 * S.d2 + S.L1) ≤ (5.6e14 * 4) * (12 * S.d2 + S.L1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (5.6e14 * 4) * (13 * S.d2) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have h5 : 20736 * (S.prec h * S.L1 ^ 2) * (Cc * 4 * (12 * S.d2 + S.L1)) ≤
        20736 * (S.prec h * S.L1 ^ 2) * (5.6e14 * 4 * (13 * S.d2)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 20736 * (S.prec h * S.L1 ^ 2) * (5.6e14 * 4 * (13 * S.d2)) =
        (20736 * 5.6e14 * 4 * 13) * (S.prec h * S.L1 ^ 2 * S.d2) := by ring
    have h7 : (20736 * 5.6e14 * 4 * 13) * (S.prec h * S.L1 ^ 2 * S.d2) ≤
        (20736 * 5.6e14 * 4 * 13) * (1 / (768 * S.L2)) := mul_le_mul_of_nonneg_left haY (by norm_num)
    have h8 : (20736 * 5.6e14 * 4 * 13) * (1 / (768 * S.L2)) ≤ (1 / 8) ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- hρ
    show (Tests.approxMomProbeOffset (S.prec h) S.L1 c (Real.sqrt S.d2) S.X.cCov (S.tol h) S.X.κp +
      Tests.approxMomProbeSlope (S.prec h) S.L1 c S.X.κp * (9 * S.X.κ * S.tol h)) ^ 2 ≤
        S.X.κ * S.tol h / 8
    rw [show 9 * S.X.κ * S.tol h = 9 * (S.X.κ * S.tol h) by ring]
    have haux := rho_aux_gen (a := S.prec h) (p := S.L1) (L := S.tol h) (κp := S.X.κp) (κ := S.X.κ)
      (cC := S.X.cCov) (R := Real.sqrt S.d2) (c := c) hap.le hL1.le htol1 S.X.κp_gt.le
      (by linarith [S.X.κ_le]) (by linarith [S.X.cCov_le, S.X.κ_le]) hc0'
    have hκp := S.X.κp_gt
    have hN : 10 * (32 * (1 + 1 / c)) + 1 ≤ 3.3e8 := by
      have h1 : 1 / c ≤ 10 ^ 6 := by
        rw [div_le_iff₀ hc0']
        have : (1 : ℝ) / 10 ^ 6 ≤ c := hc
        nlinarith
      nlinarith
    have hT0 : 0 ≤ Tests.approxMomProbeOffset (S.prec h) S.L1 c (Real.sqrt S.d2) S.X.cCov (S.tol h) S.X.κp +
        Tests.approxMomProbeSlope (S.prec h) S.L1 c S.X.κp * (9 * (S.X.κ * S.tol h)) := by
      have h1 := Tests.approxMomProbeOffset_nonneg (S.prec h) S.L1 c (Real.sqrt S.d2) S.X.cCov
        (S.tol h) S.X.κp hc0'.le (by linarith) S.X.cCov_pos.le (by linarith)
      have h2 := Tests.approxMomProbeSlope_nonneg (S.prec h) S.L1 c S.X.κp hc0'.le (by linarith)
      have := S.X.κ_pos
      have : 0 ≤ Tests.approxMomProbeSlope (S.prec h) S.L1 c S.X.κp * (9 * (S.X.κ * S.tol h)) := by
        have := S.tol_pos h
        positivity
      linarith
    have hsq2 := pow_le_pow_left₀ hT0 haux 2
    have hp0 : 0 ≤ S.L1 := by linarith
    have hw2 : (Real.sqrt (S.prec h) * S.tol h) ^ 2 = S.prec h * S.tol h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hap.le]
    have hsp : Real.sqrt S.L1 ^ 2 = S.L1 := Real.sq_sqrt hp0
    set Kc := 10 * (32 * (1 + 1 / c)) + 1 with hKcdef
    have hKc0 : 0 ≤ Kc := by positivity
    have hb : (Kc * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec h) * S.tol h)) ^ 2 =
        (Kc * S.X.κp) ^ 2 * S.L1 * (S.prec h * S.tol h ^ 2) := by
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
    have haL := S.aL_sq_le (h := h)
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
    have htl := S.tol_pos h
    calc _ ≤ (Kc * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec h) * S.tol h)) ^ 2 := hsq2
      _ = (Kc * S.X.κp) ^ 2 * S.L1 * (S.prec h * S.tol h ^ 2) := hb
      _ ≤ (Kc * S.X.κp) ^ 2 * S.L1 * (S.tol h / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_left haL (by positivity)
      _ ≤ (S.X.κ * S.L2 ^ 5 / 8) * (S.tol h / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = S.X.κ * S.tol h / 8 := by field_simp


end Side

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
