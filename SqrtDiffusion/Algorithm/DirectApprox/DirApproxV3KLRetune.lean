import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodExp
import SqrtDiffusion.Parameters.DirApproxV3KLRetuneMargins

/-!
# The forward KL stage of the schedule retuned to a small exponent `c₀`

`docs/implementation/T5-v3-kl-retune.md`.  `schedKLParams` has `c₀ = 1/32`, which the forward moments cannot supply at the quadrature posteriors
(`dirKLGood_schedKL_c0_obstruction`).  Here:

* `schedKLParamsExp S h c ϑ κ K₀ d₁`: the parameters of `schedKLParams` with `c₀ = c` (`C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `L = 12 L_h`, `η = δ = ϑ/𝔏₂`);
* `schedKLGuardsExp`: the guards `DirKLKLGuards` for every `c ∈ [10⁻⁶, 1/32]` (`10⁻⁶ = thetaLo`), with no new lower bound on `C_{𝔏₁}`
  (`DirApproxV3KLRetuneMargins`: the coefficients at `c₀ ≥ 10⁻⁶` are absorbed by `K_l^{min} ≥ 10⁵⁴`);
* `schedKLParamsExp_k0_eq`: the certificate level `k₀` does not depend on `c₀`;
* `schedKLExp_c0_admissible`, `schedKLExp_c0_admissible_free`: `c₀ = 1/425` (`d₁ ≥ 104`) and `c₀ = 1/10400` (`d₁ ≥ 1`) satisfy the exponent condition of
  `dirKLGood_last_locFull'` (`c₀ ≤ 1/131 · 16 d₁/(40 d₁ + 1218)`);
* `dirKLGoodIncl_of_expInputs_retune`: `DirKLGoodIncl` (in particular the last Euler slot, `DirKLGoodIncl.last`) at the retuned forward KL parameters, with
  every numerical condition on `kl` of `dirKLGoodIncl_of_expInputs` discharged.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution DirApproxSchedData

/-- **The forward KL parameters of the schedule at the exponent `c`**: as `schedKLParams` (`C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `L = 12 L_h`,
`η = δ = ϑ/𝔏₂`, starting moment `(κ, K₀)`, raw cache accuracy `d₁`) with the exponent `c₀ = c` in place of `1/32`. -/
def schedKLParamsExp (S : DirApproxSchedData) (h c ϑ κ K0 d1 : ℝ) : DirKLKLParams where
  c0 := c
  C0 := 1
  rate := 1
  D := 12 * S.d2
  L := 12 * S.tol h
  κ := κ
  K0 := K0
  d1 := d1
  η := ϑ / S.L2
  δ := ϑ / S.L2

/-- **The guards of the forward KL stage hold for `schedKLParamsExp`**, for every exponent `c ∈ [10⁻⁶, 1/32]`, given `ϑ` (`DirApproxV3KLFraction`), the starting
moment and `3h ≤ τ_*(κ)`.  The Chebyshev margin `hB` and the precision condition use `klBudgetExp_chebyshev`, `klPrecisionExp_ok` (`DirApproxV3KLRetuneMargins`). -/
theorem schedKLGuardsExp (S : DirApproxSchedData) {h c ϑ κ K0 d1 : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32) (hϑ : DirApproxV3KLFraction S ϑ) (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hκL : 12 ≤ κ * S.L2) :
    DirKLKLGuards S h (schedKLParamsExp S h c ϑ κ K0 d1) := by
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  have hL2 := S.L2_pos
  exact
    { hκ := hκ
      hK0 := hK0
      h3κ := S.three_h_le_tauStar hhi hκ hκL
      hc0 := lt_of_lt_of_le (by norm_num) hc
      hD := by show (1 : ℝ) ≤ 12 * S.d2; linarith
      hrate := by norm_num [schedKLParamsExp]
      hK0' := by show (1 : ℝ) ≤ 1 * (12 * S.d2); linarith
      hL := by show (1 : ℝ) ≤ 12 * S.tol h; linarith
      hLD := by show 12 * S.tol h ≤ 12 * S.d2; linarith
      hδ := div_pos hϑ.pos hL2
      hB := S.klBudgetExp_chebyshev (c := c) hc (hc1.trans (by norm_num)) hlo hhi hϑ }

/-- The certificate level `k₀ = κ_mix ℓ_mix + η + δ + klDyadicLower κ K₀ d₁ h` does not depend on `c₀`: the retune leaves `hk0` unchanged. -/
theorem schedKLParamsExp_k0_eq (S : DirApproxSchedData) (P : DirApproxParams) (h c ϑ κ K0 d1 : ℝ) :
    (schedKLParamsExp S h c ϑ κ K0 d1).k0 P h = (schedKLParams S h ϑ κ K0 d1).k0 P h := rfl

/-- **The exponent condition at `c₀ = 1/425`** (`dirKLGood_last_locFull'`, `hc0`): `1/425 ≤ (1/131)·16 d₁/(40 d₁ + 1218)` for `d₁ ≥ 104`
(`d₁ ≥ 𝔏₁ ≥ 104` at the schedule). -/
theorem schedKLExp_c0_admissible {d1 : ℝ} (hd1 : 104 ≤ d1) :
    (1 : ℝ) / 425 ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The `d₁`-free exponent condition at `c₀ = 1/10400`**: `1/10400 ≤ (1/131)·16 d₁/(40 d₁ + 1218)` for `d₁ ≥ 1`. -/
theorem schedKLExp_c0_admissible_free {d1 : ℝ} (hd1 : 1 ≤ d1) :
    (1 : ℝ) / 10400 ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `d₁ ≥ 𝔏₁ ≥ 104` at the schedule. -/
theorem schedKLExp_d1_ge (S : DirApproxSchedData) : 104 ≤ S.d1 := by
  have h := S.sched.retainedCal_n0_add_L1_le_d1
  have hn := S.sched.n0_pos
  have := S.L1_ge
  linarith

/-- `E_c² ≤ 12 L_h` on a coarse interval (`E_c ≤ √(L_h/𝔏₂)/𝔏₂`): the choice `d₁ = E_c²` of the raw cache accuracy satisfies `E_c² ≤ d₁ ≤ L`. -/
theorem schedKLExp_Ec_sq_le (S : DirApproxSchedData) {h : ℝ} (hhi : h ≤ S.hC) : S.Ec h ^ 2 ≤ 12 * S.tol h := by
  have h0 := S.Ec_nonneg h
  have h1 := S.Ec_le hhi
  have hL2 := S.L2_pos
  have hL2one := S.L2_ge_one
  have ht := S.tol_pos h
  have h2 : S.Ec h ^ 2 ≤ (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (Real.sqrt (S.tol h / S.L2) / S.L2) ^ 2 = S.tol h / S.L2 / S.L2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h4 : S.tol h / S.L2 / S.L2 ^ 2 ≤ S.tol h := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 1 ≤ S.L2 * S.L2 ^ 2 := by nlinarith [pow_pos hL2 2]
    nlinarith
  linarith

section Incl

variable (S : DirApproxSchedData) {h : ℝ}
  (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **The deterministic inclusions `DirKLGoodIncl` at the retuned forward KL parameters** (resolution of the `c₀` obstruction of `T5-v3-good-event.md`, Section 3):
for `A.kl = schedKLParamsExp S h c ϑ_kl κ K₀ (E_c²)` with the exponent `c ∈ [10⁻⁶, 1/32]` satisfying the exponent condition (`c ≤ 1/131 · 16 d₁/(40 d₁ + 1218)`; for instance
`c = 1/425` by `schedKLExp_c0_admissible` and `schedKLExp_d1_ge`, or `c = 1/10400`), every numerical condition on `kl` of `dirKLGoodIncl_of_expInputs` is discharged:
the level `16 d₁ ≤ C₀ D = 12 𝔡₂`, the precision condition (`klPrecisionExp_ok`), `d₁' = E_c²`, `E_c² ≤ 12 L_h`, and the covariance bounds
(`3 κ_mom L_h, 11 κ_mom L_h ≤ 12 L_h`, `κ_mom ≤ 3/11`).  Remaining hypotheses: the chain scalars `Num` and `κ ≤ c_s`, `K_s ≤ K₀`. -/
theorem dirKLGoodIncl_of_expInputs_retune (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (Num : DirKLGoodNum h S.d1 (S.Ec h) A.k A.kn A.kv) {c ϑk κ K0 : ℝ}
    (hkl : A.kl = schedKLParamsExp S h c ϑk κ K0 (S.Ec h ^ 2))
    (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 32)
    (hc0 : c ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (hκs : κ ≤ A.k.cs) (hKs : A.k.Ks ≤ K0) :
    DirKLGoodIncl prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k A.kn A.kv
      (S.Ec h) A.kl := by
  have hL2 := S.L2_pos
  have hL16 := S.sixteen_le_L2
  have hd1 := S.d1_pos
  have ht := S.tol_pos h
  have hκ := S.X.κ_le
  have hEc := schedKLExp_Ec_sq_le S hhi
  have hD : 16 * S.d1 ≤ 1 * (12 * S.d2) := by
    rw [S.d2_eq]; nlinarith
  have hprec : ∀ j : Fin ((schedParams S h).J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) (schedParams S h).a
      (schedParams S h).J j * 2 ^ 2 * A.kl.D ≤
      Posterior.conditioningPrecisionThreshold (A.kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (A.kl.c0 / 2) (A.kl.C0 + A.kl.c0) A.kl.rate) := by
    rw [hkl]
    exact fun j => S.klPrecisionExp_ok hc (by linarith) hlo hhi j
  refine dirKLGoodIncl_of_expInputs S prior μ s score A hlo hhi Num ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hprec
  · rw [hkl]; exact hκs
  · rw [hkl]; exact hKs
  · rw [hkl]; exact le_rfl
  · rw [hkl]; exact hEc
  · rw [hkl]; show 3 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · rw [hkl]; show 11 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · rw [hkl]; exact hc0
  · rw [hkl]; exact hD

end Incl

end SqrtDiffusion.Algorithm.DirectApprox
