import SqrtDiffusion.Parameters.DirApproxFailArith
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy

/-! # The arithmetic of the weighted first prescribed-score failure bound for the forward KL program

Manuscript (`main_upper_v3_sections`, `f52185f`): proof of `prop:predictor-certificate` (ii), `eq:prescribed-score-error`,
`lem:forward-kl-score`.  Plan: `docs/implementation/T5-v3-kl-fail-sched.md`.

Nothing here is probabilistic.  For `S : DirApproxSchedData` and every `h` (only `h̄ = max {h, h_f}` enters):

* `dirApproxV3KLEvalTotal`: the number of score evaluations of the coarse step of the forward KL program (no anchor
  query, no mixed-time evaluations); `dirApproxV3KLEvalTotal_le_L2`: it is at most `256 C₀⁴ 𝔏₂`;
* `dirApproxV3KL_threshold_bound`: the Markov quotient for the manuscript's single threshold `θ = c_cov √a_h L_h`
  (`eq:prescribed-score-error`) is `(N C_dom/(c_cov² c_a)) 𝔏₂⁸ h̄ ε_sc²/η`;
* `dirApproxV3KL_replica_arith`: the replica term `C(1+B_δ)(v_+ - 1)² ε² 𝔏₂²/(a_h ϑ²)` of `lem:forward-kl-score` with
  `v_+ = e^{3h}` is at most `(288 C (1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

/-- The number of score evaluations of a coarse local step of the forward KL program before the reverse SDE step:
the raw cache (`1`), the starting run and the `J + 1` Euler quadrature points (`2 J_cov` evaluations each), `K_Pic` rounds
(`J (J - 1) + 1` distinct node estimates and `2 J²` auxiliary points with `2 J_cov` evaluations) and the `J N_val + 1`
distinct validation estimates.  This is `dirApproxV3KLCoarseAllowance`. -/
def dirApproxV3KLEvalTotal (J Jc K Nv : ℕ) : ℕ :=
  (1 + (2 * Jc + (J + 1) * (2 * Jc))) + K * (J * (J - 1) + 1 + 2 * J ^ 2 * (2 * Jc)) + (J * Nv + 1)

/-- For `J = K = J_cov` the KL count is at most the v2 count `dirApproxCoarseEvalCount` (the difference is
`J - J² + 3J³ + J N_val ≥ 0`). -/
theorem dirApproxV3KLEvalTotal_le_v2 {J : ℕ} (hJ : 1 ≤ J) (Nv : ℕ) :
    dirApproxV3KLEvalTotal J J J Nv ≤ dirApproxCoarseEvalCount J J J Nv := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  unfold dirApproxV3KLEvalTotal dirApproxCoarseEvalCount
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n), Nat.zero_le (n * n * n * n),
    Nat.zero_le (n * Nv), Nat.zero_le Nv]

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- The KL count of the schedule is at most `256 C₀⁴ 𝔏₂`. -/
theorem dirApproxV3KLEvalTotal_le_L2 :
    (dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
  have h1 := dirApproxV3KLEvalTotal_le_v2 S.one_le_J (S.Jval - 1)
  have h2 : (dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) : ℝ) ≤
      (dirApproxCoarseEvalCount S.J S.J S.J (S.Jval - 1) : ℝ) := by exact_mod_cast h1
  exact h2.trans S.dirApproxFail_coarseCount_le_L2

/-- The manuscript's prescribed threshold `θ = c_cov √a_h L_h` is positive. -/
theorem klThreshold_pos (h : ℝ) : 0 < S.X.cCov * Real.sqrt (S.prec h) * S.tol h := by
  have := S.X.cCov_pos
  have := S.prec_pos h
  have := S.tol_pos h
  positivity

/-- **The Markov quotient under `eq:schedule`, threshold `θ = c_cov √a_h L_h`**:
`N C ε²/θ² = (N C/(c_cov² c_a)) 𝔏₂⁸ h̄ ε²/η`. -/
theorem dirApproxV3KL_threshold_bound (h N Cdom ε2 : ℝ) :
    N * Cdom * ε2 / (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 =
      (N * Cdom / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta := by
  have h4 := S.dirApproxFail_threshold_bound h N Cdom ε2
  have hc := S.X.cCov_pos
  have hsq : (S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2) ^ 2 =
      (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 / 4 := by ring
  rw [hsq] at h4
  have hp : 0 < (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 := by
    have := S.klThreshold_pos h
    positivity
  have e : N * Cdom * ε2 / (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 =
      (N * Cdom * ε2 / ((S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 / 4)) / 4 := by
    field_simp
  rw [e, h4]
  have hη := S.eta_pos'
  have hca := S.c.ca_pos
  field_simp

/-- **The coarse Markov-union coefficient**: if `N ≤ 256 C₀⁴ 𝔏₂`, then
`N C ε²/θ² ≤ (256 C₀⁴ C/(c_cov² c_a)) 𝔏₂⁹ h̄ ε²/η` for `θ = c_cov √a_h L_h`. -/
theorem dirApproxV3KL_markov_sched {h N Cdom ε2 : ℝ} (hCd : 0 ≤ Cdom) (hε : 0 ≤ ε2)
    (hN : N ≤ 256 * S.c.C0 ^ 4 * S.L2) :
    N * Cdom * ε2 / (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ^ 2 ≤
      (256 * S.c.C0 ^ 4 * Cdom / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h * ε2 / S.eta := by
  rw [S.dirApproxV3KL_threshold_bound h N Cdom ε2]
  have hcoef : 0 ≤ S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta := by
    have := S.barH_pos' h; have := S.eta_pos'; have := S.L2_pos; positivity
  have hpos : 0 ≤ Cdom / (S.X.cCov ^ 2 * S.c.ca) := by
    have := S.X.cCov_pos; have := S.c.ca_pos; positivity
  calc (N * Cdom / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta
      = (Cdom / (S.X.cCov ^ 2 * S.c.ca)) * N * (S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta) := by ring
    _ ≤ (Cdom / (S.X.cCov ^ 2 * S.c.ca)) * (256 * S.c.C0 ^ 4 * S.L2) *
          (S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta) := by gcongr
    _ = (256 * S.c.C0 ^ 4 * Cdom / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h * ε2 / S.eta := by
        ring

/-- **The replica term of `lem:forward-kl-score` under `eq:schedule`.**  With `v_+ = e^{3h}`,
`3 h ≤ log 2` and `0 ≤ h`:
`8 C (1+B_δ) (v_+ - 1)² ε² 𝔏₂²/(a_h ϑ²) ≤ (288 C (1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε²/η`. -/
theorem dirApproxV3KL_replica_arith {h C Bδ ε ϑ : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hC : 0 ≤ C) (hB : 0 ≤ Bδ) (hϑ : 0 < ϑ) :
    8 * C * (1 + Bδ) * (Real.exp (3 * h) - 1) ^ 2 * ε ^ 2 * S.L2 ^ 2 / (S.prec h * ϑ ^ 2) ≤
      (288 * C * (1 + Bδ) * (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2))) * S.sched.barH h * ε ^ 2 / S.eta := by
  have ha := S.prec_pos h
  have hsq := (Tests.exp_three_mul_scale_bounds h hh hupper).2.2.2.1
  have hmix := S.dirApproxFail_mixed_le hh hϑ (sq_nonneg ε)
  have hK : 0 ≤ 8 * C * (1 + Bδ) := by positivity
  have hK' : 0 ≤ 288 * C * (1 + Bδ) := by positivity
  calc 8 * C * (1 + Bδ) * (Real.exp (3 * h) - 1) ^ 2 * ε ^ 2 * S.L2 ^ 2 / (S.prec h * ϑ ^ 2)
      = (8 * C * (1 + Bδ)) * ((Real.exp (3 * h) - 1) ^ 2 * (S.L2 ^ 2 * ε ^ 2 / (S.prec h * ϑ ^ 2))) := by
        ring
    _ ≤ (8 * C * (1 + Bδ)) * ((36 * h ^ 2) * (S.L2 ^ 2 * ε ^ 2 / (S.prec h * ϑ ^ 2))) := by
        gcongr
    _ = (288 * C * (1 + Bδ)) * (S.L2 ^ 2 * h ^ 2 * ε ^ 2 / (S.prec h * ϑ ^ 2)) := by ring
    _ ≤ (288 * C * (1 + Bδ)) * ((S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)) * S.sched.barH h * ε ^ 2 / S.eta) :=
        mul_le_mul_of_nonneg_left hmix hK'
    _ = _ := by ring

end DirApproxSchedData

end SqrtDiffusion.Parameters
