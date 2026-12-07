import SqrtDiffusion.Parameters.DirApproxSchedData

/-! # Scale facts of the direct approximate-score step, and the margins of item (3)

For `S : DirApproxSchedData` and a coarse interval `h_f ≤ h ≤ h_c`:

* `S.scale`: the constants-only `CoarseTrajectoryScale J 𝔏₂ d₁ h L_h C_*` (reuse of
  `ExactSchedule.coarseTrajectory_scale` through `schedBridge_window`);
* `S.E_le`: `E_h ≤ σ/𝔏₂`, `σ = √(L_h/𝔏₂)`;
* `S.Ec_le`: the cache error `E_c ≤ σ/𝔏₂`; `S.epsN_le`: `ε_n ≤ σ`; `S.j0_le`: `j₀ ≤ 3/𝔏₂`;
* `S.margins`: `hEc`, `hδ`, `hrate` of `dirCert_positiveTested_of_scale` and `dirProp_rounds_tested_of_scale`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem retained : RetainedCalibration S.c S.A := S.cal.1

theorem L1_ge : 104 ≤ S.L1 := S.sched.common.retainedCal_hundred_le_L1 S.A S.retained

theorem one_lt_L1 : 1 < S.L1 := S.sched.common.one_lt_L1
theorem one_lt_L2 : 1 < S.L2 := S.sched.common.one_lt_L2
theorem L1_pos : 0 < S.L1 := S.sched.common.L1_pos
theorem L2_pos : 0 < S.L2 := S.sched.common.L2_pos
theorem d1_pos : 0 < S.d1 := S.sched.common.d1_pos
theorem d2_pos : 0 < S.d2 := S.sched.common.d2_pos
theorem d2_eq : S.d2 = S.L2 * S.d1 := rfl

theorem sixteen_le_L2 : 16 ≤ S.L2 := S.sched.common.retainedCal_sixteen_le_L2 S.A S.retained

/-- `L1^m ≤ L2` for `m ≤ C_{L2}`. -/
theorem L1_pow_le_L2 {m : ℕ} (hm : m ≤ S.c.CL2) : S.L1 ^ m ≤ S.L2 := by
  have hm' : m ≤ S.sched.common.constants.CL2 * 1 := by
    have : m ≤ S.sched.common.constants.CL2 := hm
    omega
  have h1 := S.sched.common.retainedCal_L1_pow_le_L2_pow (a := m) (b := 1) hm'
  rw [pow_one] at h1
  exact h1

theorem CL2_ge : 2 * (S.A.ml + S.A.COmega + 4) ≤ S.c.CL2 := S.retained.2.1

theorem CL2_ge_eight : 8 ≤ S.c.CL2 := by
  have := S.CL2_ge
  have := S.bounds.ml_ge
  omega

/-- `L2 ≥ L1^8`. -/
theorem L1_pow_eight_le_L2 : S.L1 ^ 8 ≤ S.L2 := S.L1_pow_le_L2 S.CL2_ge_eight

theorem L1_le_L2 : S.L1 ≤ S.L2 := by
  have h := S.L1_pow_le_L2 (m := 1) (by have := S.CL2_ge_eight; omega)
  simpa using h

theorem L1_sq_le_L2 : S.L1 ^ 2 ≤ S.L2 := S.L1_pow_le_L2 (by have := S.CL2_ge_eight; omega)

theorem Kl_le_L1 : S.A.Kl ≤ S.L1 := by
  have h1 := S.sched.common.retainedCal_Kl_le S.A S.retained
  have hθ := S.A.θ_le_one
  have hL := S.L1_pos
  have : S.A.θ / 2 * S.L1 ≤ S.L1 := by nlinarith [S.A.θ_pos]
  exact h1.trans this

/-- Every absolute coefficient at most `dirApproxKlMin` is at most `L1`. -/
theorem K_le_L1 {K : ℝ} (hK : K ≤ dirApproxKlMin S.X) : K ≤ S.L1 :=
  hK.trans (S.bounds.Kl_ge.trans S.Kl_le_L1)

/-- Generic absorption of an absolute coefficient into the loss `K_l 𝔏₁^{m_l}`. -/
theorem absorb {K X : ℝ} (hK : K ≤ dirApproxKlMin S.X) (hX : 0 ≤ X) :
    K * X ≤ S.A.Kl * S.L1 ^ S.A.ml * X := by
  have h1 : K ≤ S.A.Kl := hK.trans S.bounds.Kl_ge
  have h2 : 1 ≤ S.L1 ^ S.A.ml := one_le_pow₀ S.one_lt_L1.le
  have h3 : 0 ≤ S.A.Kl := le_trans (by linarith [S.A.one_le_Kl]) le_rfl
  calc K * X ≤ S.A.Kl * X := mul_le_mul_of_nonneg_right h1 hX
    _ ≤ S.A.Kl * S.L1 ^ S.A.ml * X := by
        have : S.A.Kl * 1 ≤ S.A.Kl * S.L1 ^ S.A.ml := mul_le_mul_of_nonneg_left h2 h3
        nlinarith

/-! ### The coarse scale -/

/-- The source scalar guards `CoarseTrajectoryScale` on a coarse interval. -/
theorem scale {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    CoarseTrajectoryScale S.J S.L2 S.d1 h (S.tol h) S.X.Cstar := by
  have hcal : CoarseTrajectoryCalibration S.c S.X.Cstar := S.cal.2.1.1
  have hw := S.sched.schedBridge_window (schedBridgeExact S.c S.data) hlo hhi
  have := (schedBridgeExact S.c S.data).coarseTrajectory_scale (by linarith [S.X.Cstar_ge]) hcal hw.1 hw.2
  have ht : (schedBridgeExact S.c S.data).tolerance h = S.tol h :=
    (S.sched.schedBridge_tolerance_eq (schedBridgeExact S.c S.data) h).symm
  rw [ht] at this
  exact this

/-! ### Smallness of `E_h`, `E_c`, `ε_n`, `j₀` -/

/-- `E_h ≤ σ/𝔏₂` with `σ = √(L_h/𝔏₂)`. -/
theorem E_le {h : ℝ} :
    S.E h ≤ Real.sqrt (S.tol h / S.L2) / S.L2 := by
  show S.sched.retainedCalE h ≤ Real.sqrt (S.sched.tolerance h / S.sched.common.L2) / S.sched.common.L2
  have hL : 0 < S.sched.common.L2 := S.sched.common.L2_pos
  have ht := S.sched.tolerance_pos h
  have hE := S.sched.retainedCal_E_sq h
  have hη := S.sched.retainedCal_eta_le_inv_L2
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hs0 : 0 ≤ Real.sqrt (S.sched.tolerance h / S.sched.common.L2) / S.sched.common.L2 := by positivity
  apply le_of_sq_le_sq _ hs0
  rw [hE, div_pow, Real.sq_sqrt (by positivity)]
  have hη0 := S.sched.eta_pos
  have h1 : S.c.ca * S.sched.eta ≤ 1 / S.sched.common.L2 := by
    calc S.c.ca * S.sched.eta ≤ 1 * S.sched.eta :=
          mul_le_mul_of_nonneg_right (by linarith) hη0.le
      _ = S.sched.eta := one_mul _
      _ ≤ 1 / S.sched.common.L2 := hη
  have h3 : S.c.ca * S.sched.eta * S.sched.tolerance h ≤ S.sched.tolerance h / S.sched.common.L2 := by
    calc S.c.ca * S.sched.eta * S.sched.tolerance h ≤ 1 / S.sched.common.L2 * S.sched.tolerance h :=
          mul_le_mul_of_nonneg_right h1 ht.le
      _ = _ := by ring
  exact div_le_div_of_nonneg_right h3 (by positivity)


/-- The elementary bound on the cache error, in pure real variables: with `u = √a L`. -/
theorem dirApprox_Ec_aux {a p L κp κ cC e : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) (hL : 1 ≤ L) (hκp : 1 ≤ κp)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (hcC : cC ≤ 1) (he : e ≤ 1) :
    1056 * κp * Real.sqrt (a * p) * e + cC * Real.sqrt a * L + 1056 * κp * Real.sqrt (a * p) * (3 * (κ * L)) ≤
      (4224 * κp * p + 1) * (Real.sqrt a * L) := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hq : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsq : Real.sqrt (a * p) = Real.sqrt a * Real.sqrt p := Real.sqrt_mul ha p
  have hq0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hqL : Real.sqrt p ≤ p * L := by nlinarith
  have hs : Real.sqrt (a * p) ≤ p * (Real.sqrt a * L) := by
    rw [hsq]
    calc Real.sqrt a * Real.sqrt p ≤ Real.sqrt a * (p * L) := mul_le_mul_of_nonneg_left hqL hsa
      _ = p * (Real.sqrt a * L) := by ring
  have hκpp : 0 ≤ 1056 * κp := by linarith
  have h0 : 0 ≤ Real.sqrt (a * p) := Real.sqrt_nonneg _
  have hsl : 0 ≤ Real.sqrt a * L := by positivity
  have t1 : 1056 * κp * Real.sqrt (a * p) * e ≤ 1056 * κp * (p * (Real.sqrt a * L)) := by
    have : Real.sqrt (a * p) * e ≤ p * (Real.sqrt a * L) := by
      have : Real.sqrt (a * p) * e ≤ Real.sqrt (a * p) * 1 := mul_le_mul_of_nonneg_left he h0
      linarith
    nlinarith
  have t2 : 1056 * κp * Real.sqrt (a * p) * (3 * (κ * L)) ≤ 1056 * κp * (3 * p * (Real.sqrt a * L)) := by
    have h2 : Real.sqrt (a * p) * (3 * (κ * L)) ≤ (3 * p) * (Real.sqrt a * L) := by
      calc Real.sqrt (a * p) * (3 * (κ * L)) = (3 * κ * Real.sqrt p) * (Real.sqrt a * L) := by
            rw [hsq]; ring
        _ ≤ (3 * p) * (Real.sqrt a * L) := by
            apply mul_le_mul_of_nonneg_right _ hsl
            nlinarith
    have := mul_le_mul_of_nonneg_left h2 hκpp
    linarith
  have t3 : cC * Real.sqrt a * L ≤ 1 * (Real.sqrt a * L) := by nlinarith
  nlinarith [mul_nonneg hκpp hsl, mul_nonneg (mul_nonneg hκpp hsl) (by linarith : (0:ℝ) ≤ p)]


/-- `E_c ≤ E_h`: the cache error `offset + slope · 3κL_h` is `≲ 𝔏₁ E_h/𝔏₂`. -/
theorem Ec_le_E {h : ℝ} (hhi : h ≤ S.hC) : S.Ec h ≤ S.E h := by
  have hL2 := S.L2_pos
  have hp1 : (1 : ℝ) ≤ S.L1 := S.one_lt_L1.le
  have ht : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have hsa : Real.sqrt (S.prec h) * S.tol h = S.E h / S.L2 :=
    S.sched.retainedCal_sqrt_precision_mul_tolerance h
  have hE := S.E_le (h := h)
  have ha0 := S.sched.precision_pos h
  have hk := S.K_le_L1 (K := 4225 * S.X.κp) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.1
    nlinarith [(dirApproxM_ge S.X).1]))
  have hexp : Real.exp (-(1 / 32) * Real.sqrt S.d2 ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.sqrt S.d2 ^ 2 := by positivity
    nlinarith
  have hsl : Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp =
      1056 * S.X.κp * Real.sqrt (S.prec h * S.L1) := by
    unfold Tests.approxMomProbeSlope
    norm_num
    ring
  have haux := dirApprox_Ec_aux (a := S.prec h) (p := S.L1) (L := S.tol h) (κp := S.X.κp) (κ := S.X.κ)
    (cC := S.X.cCov) (e := Real.exp (-(1 / 32) * Real.sqrt S.d2 ^ 2 / 8)) ha0.le hp1 ht S.X.κp_gt.le
    S.X.κ_pos.le (by linarith [S.X.κ_le]) (by linarith [S.X.cCov_le, S.X.κ_le]) hexp
  have hEc : S.Ec h ≤ (4224 * S.X.κp * S.L1 + 1) * (Real.sqrt (S.prec h) * S.tol h) := by
    unfold DirApproxSchedData.Ec Tests.approxMomProbeOffset
    rw [hsl]
    exact haux
  rw [hsa] at hEc
  have h1 : 4224 * S.X.κp * S.L1 + 1 ≤ S.L2 := by
    have : 4225 * S.X.κp ≤ S.L1 := hk
    have h2 := S.L1_sq_le_L2
    nlinarith [S.X.κp_gt]
  have h3 : (4224 * S.X.κp * S.L1 + 1) * (S.E h / S.L2) ≤ S.L2 * (S.E h / S.L2) :=
    mul_le_mul_of_nonneg_right h1 (by have := S.sched.retainedCal_E_nonneg h; positivity)
  have h4 : S.L2 * (S.E h / S.L2) = S.E h := by field_simp
  linarith

/-- `E_c ≤ σ/𝔏₂`. -/
theorem Ec_le {h : ℝ} (hhi : h ≤ S.hC) :
    S.Ec h ≤ Real.sqrt (S.tol h / S.L2) / S.L2 :=
  (S.Ec_le_E hhi).trans S.E_le


/-- `ε_n = K_est E_h ≤ σ`. -/
theorem epsN_le {h : ℝ} : S.epsN h ≤ Real.sqrt (S.tol h / S.L2) := by
  have hL2 := S.L2_pos
  have hE := S.E_le (h := h)
  have hE0 := S.sched.retainedCal_E_nonneg h
  have hK : S.A.Kest ≤ S.L1 := S.bounds.Kest_le.trans S.Kl_le_L1
  have hK0 : 0 ≤ S.A.Kest := S.A.Kest_nonneg
  have h1 : S.A.Kest * S.E h ≤ S.L2 * (Real.sqrt (S.tol h / S.L2) / S.L2) :=
    mul_le_mul (hK.trans S.L1_le_L2) hE hE0 hL2.le
  have h2 : S.L2 * (Real.sqrt (S.tol h / S.L2) / S.L2) = Real.sqrt (S.tol h / S.L2) := by
    field_simp
  unfold DirApproxSchedData.epsN
  linarith


theorem extra : DirApproxExtra S.c S.X := S.cal.2.2.2

theorem CL1_le_L1 : S.c.CL1 ≤ S.L1 := S.sched.common.reservation_CL1_le_L1

/-- `e^{-𝔏₁} ≤ 1/(60 𝔏₂²)` (log budget with `A = log 60`, `B = 2 C_{L2}`). -/
theorem exp_neg_L1_le : Real.exp (-S.L1) ≤ 1 / (60 * S.L2 ^ 2) := by
  have hx : 1 ≤ S.L1 := S.one_lt_L1.le
  have h1 : 2 * Real.log 60 ≤ S.L1 := S.extra.2.2.1.trans S.CL1_le_L1
  have h2 : (4 * (2 * (S.c.CL2 : ℝ)) / 1) ^ 2 ≤ S.L1 := by
    have := S.extra.1
    have e : (4 * (2 * (S.c.CL2 : ℝ)) / 1) ^ 2 = 64 * (S.c.CL2 : ℝ) ^ 2 := by ring
    rw [e]
    exact this.trans S.CL1_le_L1
  have hb := retainedCal_log_budget (A := Real.log 60) (B := 2 * (S.c.CL2 : ℝ)) (θ := 1) (x := S.L1)
    (by positivity) one_pos hx (by simpa using h1) h2
  have hlog : Real.log (S.L2 ^ 2) = 2 * ((S.c.CL2 : ℝ) * Real.log S.L1) := by
    have hCL : (S.c.CL2 : ℝ) = (S.sched.common.constants.CL2 : ℝ) := rfl
    rw [Real.log_pow, S.sched.common.retainedCal_log_L2, hCL]; push_cast; ring
  have hL2 := S.L2_pos
  have : -S.L1 ≤ -(Real.log 60 + Real.log (S.L2 ^ 2)) := by
    rw [hlog]; nlinarith
  calc Real.exp (-S.L1) ≤ Real.exp (-(Real.log 60 + Real.log (S.L2 ^ 2))) := Real.exp_le_exp.2 this
    _ = 1 / (60 * S.L2 ^ 2) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_neg,
          Real.exp_log (by positivity)]
        field_simp

/-- `j₀ ≤ 3/𝔏₂` on every interval `h ∈ (0, h_c]`. -/
theorem j0_le {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) : S.j0 h ≤ 3 / S.L2 := by
  have hL2 := S.L2_pos
  have hmar := S.sched.retainedCal_mixed_time_margin S.A S.retained hh hhi
  have hab := S.absorb (K := 342144) (X := S.L1 * (h * S.tol h) + h ^ 2 * S.d2)
    (le_dirApproxKlMin (by
      have := (dirApproxM_ge S.X).1
      nlinarith)) (by
      have := S.sched.tolerance_pos h
      have := S.d2_pos
      have := S.L1_pos
      positivity)
  have hθ : S.A.θ ≤ 1 / 4 := S.bounds.θ_le.trans (by
    unfold dirApproxThetaMax
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hexp := S.exp_neg_L1_le
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hB : Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) ≤
      114048 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 5 * Real.exp (-S.L1) := by
    unfold Tests.mixedTimeSourceBudget
    have e1 : Real.exp (-1 * S.L1) = Real.exp (-S.L1) := by ring_nf
    rw [e1]
    have := S.sched.tolerance_pos h
    have := S.d2_pos
    have := S.L1_pos
    have h1 : 0 ≤ S.L1 * (h * S.tol h) := by positivity
    norm_num
    nlinarith
  have hB0 : 0 ≤ Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) := by
    unfold Tests.mixedTimeSourceBudget
    have := S.sched.tolerance_pos h
    have := S.d2_pos
    have := S.L1_pos
    positivity
  have h3 : Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) ≤
      342144 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 15 * Real.exp (-S.L1) := by
    calc _ ≤ 3 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) :=
          mul_le_mul_of_nonneg_right he hB0
      _ ≤ 3 * (114048 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) + 5 * Real.exp (-S.L1)) := by linarith
      _ = _ := by ring
  have h4 : 15 * Real.exp (-S.L1) ≤ 1 / (4 * S.L2) := by
    have h5 : 15 * (1 / (60 * S.L2 ^ 2)) = 1 / (4 * S.L2 ^ 2) := by field_simp; ring
    have h6 : 1 / (4 * S.L2 ^ 2) ≤ 1 / (4 * S.L2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [S.one_lt_L2])
    have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 15)
    linarith
  have h7 : 342144 * (S.L1 * (h * S.tol h) + h ^ 2 * S.d2) ≤ 1 / (4 * S.L2) := by
    have h8 : S.A.θ / S.L2 ≤ 1 / (4 * S.L2) := by
      rw [div_le_div_iff₀ hL2 (by positivity)]
      nlinarith
    exact hab.trans (hmar.trans h8)
  have hκ : S.X.κmix * (1 / S.L2) ≤ 2 * (1 / S.L2) :=
    mul_le_mul_of_nonneg_right S.X.κmix_le (by positivity)
  unfold DirApproxSchedData.j0
  have h9 : 3 / S.L2 = 2 * (1 / S.L2) + 3 * (1 / (4 * S.L2)) + 1 / (4 * S.L2) := by
    field_simp; ring
  have h10 : 2 / S.L2 = 2 * (1 / S.L2) := by ring
  linarith


theorem Ec_nonneg (h : ℝ) : 0 ≤ S.Ec h := by
  have ht := S.sched.tolerance_pos h
  have hκp := S.X.κp_gt
  have hsl := Tests.approxMomProbeSlope_nonneg (S.prec h) S.L1 (1 / 32) S.X.κp (by norm_num) (by linarith)
  have hof := Tests.approxMomProbeOffset_nonneg (S.prec h) S.L1 (1 / 32) (Real.sqrt S.d2) S.X.cCov
    (S.tol h) S.X.κp (by norm_num) (by linarith) S.X.cCov_pos.le ht.le
  have := S.X.κ_pos
  unfold DirApproxSchedData.Ec
  have : 0 ≤ Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (3 * (S.X.κ * S.tol h)) := by
    positivity
  linarith

theorem epsN_nonneg (h : ℝ) : 0 ≤ S.epsN h :=
  mul_nonneg S.A.Kest_nonneg (S.sched.retainedCal_E_nonneg h)

theorem three_h_le_log_two {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) : 3 * h ≤ Real.log 2 :=
  (S.scale hlo hhi).computed_three_h_le_log_two

/-- **Item (3).** The margins `hEc`, `hδ`, `hrate` of `dirCert_positiveTested_of_scale` and
`dirProp_rounds_tested_of_scale`, for the parameters of `eq:schedule` on a coarse interval
`h_f ≤ h ≤ h_c`, with `E_c = S.Ec h`, `ε_n = S.epsN h = K_est E_h`, `j₀ = S.j0 h`, `κ = X.κ`,
`b = 𝔏₂`, `L = L_h`, `C_* = X.Cstar`. -/
theorem margins {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 ∧
    (Real.exp (3 * h) - 1) * S.Ec h +
        dirApproxShiftRadius S.J S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) ≤
      coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ∧
    S.j0 h + 6 * dirApproxShiftRadius S.J S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) *
        Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius S.J S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤
      4 / S.L2 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  exact dirApprox_margins_of_scale (S.scale hlo hhi) S.X.Cstar_ge S.A.cRho_le_one S.X.κ_le
    (S.Ec_nonneg h) (S.epsN_nonneg h) (S.Ec_le hhi) S.epsN_le (S.j0_le hh hhi)

end DirApproxSchedData

end SqrtDiffusion.Parameters
