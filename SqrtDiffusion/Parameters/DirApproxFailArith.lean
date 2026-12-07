import SqrtDiffusion.Parameters.DirApproxSchedScales
import SqrtDiffusion.Parameters.DirApproxSchedPrecision

/-! # The arithmetic of the weighted first prescribed-score failure bound (`prop:predictor-certificate` (ii))

Manuscript: `predictor_approximate_scores.tex`, proof of `prop:predictor-certificate`, item (ii).  The per-evaluation
Markov bound is

  `C_dom ε_sc² / θ²`,   `θ = c_cov √a_h L_h`   (`eq:prescribed-score-error`),

and `eq:schedule` gives `a_h L_h² = c_a η / (𝔏₂⁸ h̄)`, hence `ε_sc² / (a_h L_h²) = 𝔏₂⁸ h̄ ε_sc² / (c_a η)`.
This module proves, for `S : DirApproxSchedData` and every `h > 0` (coarse intervals, fine intervals and shortened
boundary intervals alike, since only `h̄ = max {h, h_f}` enters):

* `dirApproxFail_inv_prec_mul_tol_sq`: `1 / (a_h L_h²) = 𝔏₂⁸ h̄ / (c_a η)`;
* `dirApproxFail_threshold_bound`: the Markov quotient with the threshold `c_cov √a_h L_h / 2` (the anchor
  threshold `δ₀` of `schedPropConsts`) equals `(4 N C_dom / (c_cov² c_a)) 𝔏₂⁸ h̄ ε_sc² / η`;
* `dirApproxFail_coarseCount_le`, `dirApproxFail_fineCount_le`: the numbers of score evaluations of a coarse and of
  a fine local step are at most `256 C₀⁴ 𝔏₁⁴` and `4 C₀² 𝔏₁²`, hence at most `256 C₀⁴ 𝔏₂`;
* `dirApproxFail_mixed_le`: the mixed-time term `𝔏₂² h² ε_sc² / (a_h θ²)` is at most
  `(𝔏₂² / (c_a θ²)) h̄ ε_sc²/η` (this is where `h ≤ h̄` is used).

Nothing here is probabilistic.  All constants are explicit; the manuscript's `𝔏₂^C` is `𝔏₂⁹` (coarse and fine
evaluations) and `𝔏₂²` (mixed-time test), with the explicit absolute coefficients displayed above.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem eta_pos' : 0 < S.eta := S.sched.eta_pos

theorem barH_pos' (h : ℝ) : 0 < S.sched.barH h := S.sched.barH_pos h

/-- `h ≤ h̄ = max {h, h_f}`. -/
theorem le_barH (h : ℝ) : h ≤ S.sched.barH h := le_max_left _ _

/-- **`1 / (a_h L_h²) = 𝔏₂⁸ h̄ / (c_a η)`** (`eq:schedule`: `a_h = c_a η h̄`, `L_h = 1/(𝔏₂⁴ h̄)`). -/
theorem dirApproxFail_inv_prec_mul_tol_sq (h : ℝ) :
    1 / (S.prec h * S.tol h ^ 2) = S.L2 ^ 8 * S.sched.barH h / (S.c.ca * S.eta) := by
  have hb := S.barH_pos' h
  have hL := S.L2_pos
  have hη := S.eta_pos'
  have hca := S.c.ca_pos
  have e : S.sched.barH h * S.tol h = 1 / S.L2 ^ 4 := S.sched.retainedCal_barH_mul_tolerance h
  have ht := S.tol_pos h
  have hp : S.prec h = S.c.ca * S.eta * S.sched.barH h := rfl
  have h1 : S.tol h = 1 / (S.L2 ^ 4 * S.sched.barH h) := by
    field_simp
    field_simp at e
    linarith
  rw [hp, h1]
  field_simp

/-- The threshold `c_cov √a_h L_h / 2` is positive. -/
theorem failThreshold_pos (h : ℝ) : 0 < S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2 := by
  have := S.X.cCov_pos
  have := S.prec_pos h
  have := S.tol_pos h
  positivity

/-- **The Markov quotient under `eq:schedule`.**  For nonnegative `N` (number of evaluations), `C_dom` and `ε_sc²`,
`N C_dom ε_sc² / θ² = (4 N C_dom / (c_cov² c_a)) 𝔏₂⁸ h̄ ε_sc² / η` with `θ = c_cov √a_h L_h / 2`. -/
theorem dirApproxFail_threshold_bound (h N Cdom ε2 : ℝ) :
    N * Cdom * ε2 / (S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2) ^ 2 =
      (4 * N * Cdom / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 8 * S.sched.barH h * ε2 / S.eta := by
  have hp := S.prec_pos h
  have hc := S.X.cCov_pos
  have hη := S.eta_pos'
  have hca := S.c.ca_pos
  have hinv := S.dirApproxFail_inv_prec_mul_tol_sq h
  have hsq : (S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2) ^ 2 =
      S.X.cCov ^ 2 * (S.prec h * S.tol h ^ 2) / 4 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  have hne : S.prec h * S.tol h ^ 2 ≠ 0 := by
    have := S.tol_pos h
    positivity
  rw [hsq]
  have h2 : (S.prec h * S.tol h ^ 2) = (S.L2 ^ 8 * S.sched.barH h / (S.c.ca * S.eta))⁻¹ := by
    rw [← hinv, one_div, inv_inv]
  rw [h2]
  have hL := S.L2_pos
  have hb := S.barH_pos' h
  field_simp

/-! ### Counts of score evaluations -/

theorem J_le' : (S.J : ℝ) ≤ 2 * S.c.C0 * S.L1 := by
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  have h1 : (S.J : ℝ) < S.c.C0 * S.L1 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  nlinarith

theorem one_le_J : 1 ≤ S.J := by
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  show 1 ≤ ⌈S.c.C0 * S.L1⌉₊
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

theorem Jval_le' : (S.Jval : ℝ) ≤ 2 * S.c.C0 * S.L1 ^ 2 := by
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  have h1 : (S.Jval : ℝ) < S.c.C0 * S.L1 ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  nlinarith [sq_nonneg S.L1]

theorem one_le_Jval : 1 ≤ S.Jval := by
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  show 1 ≤ ⌈S.c.C0 * S.L1 ^ 2⌉₊
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

end DirApproxSchedData

/-- The number of score evaluations of a direct coarse local step that carry a prescribed score error bound
(everything but the mixed-time test): `1 + 2 J_cov` in each of the starting and Euler look-ahead tests,
`K_Pic · 2J²` auxiliary tests with `1 + 2 J_cov` evaluations, `K_Pic · J²` Picard nodes with 2 evaluations
(anchor and query point), and `J (N_val + 1)` validation nodes with 2 evaluations.  (Shared endpoints are never
read, so this over-counts; an upper bound is all that is used.) -/
def dirApproxCoarseEvalCount (J Jc K Nv : ℕ) : ℕ :=
  2 * (1 + 2 * Jc) + K * (2 * J ^ 2) * (1 + 2 * Jc) + K * J ^ 2 * 2 + J * (Nv + 1) * 2

/-- The number of score evaluations of a fine local step: the anchor estimate of the cache and one fine estimate
(a single evaluation) at each of the `J - 1` fresh nodes of each of the `K` rounds. -/
def dirApproxFineEvalCount (K J : ℕ) : ℕ := 1 + K * (J - 1)

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `N_coarse ≤ 256 C₀⁴ 𝔏₁⁴` (`J = K_Pic = J_cov = ⌈C₀ 𝔏₁⌉`, `J_val = ⌈C₀ 𝔏₁²⌉`). -/
theorem dirApproxFail_coarseCount_le :
    (dirApproxCoarseEvalCount S.J S.J S.J (S.Jval - 1) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L1 ^ 4 := by
  have hJ1 : (1 : ℝ) ≤ S.J := by exact_mod_cast S.one_le_J
  have hJm := S.J_le'
  have hV := S.Jval_le'
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  have hv1 : 1 ≤ S.Jval := S.one_le_Jval
  have hcast : ((S.Jval - 1 + 1 : ℕ) : ℝ) = S.Jval := by
    rw [Nat.sub_add_cancel hv1]
  unfold dirApproxCoarseEvalCount
  push_cast
  rw [show ((S.Jval - 1 : ℕ) : ℝ) + 1 = S.Jval by exact_mod_cast hcast]
  set x : ℝ := (S.J : ℝ) with hxdef
  set m : ℝ := 2 * S.c.C0 * S.L1
  have hm2 : 2 ≤ m := by nlinarith
  have hL_le : S.L1 ≤ m := by nlinarith
  have hx4 : x ^ 3 ≤ x ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3]
  have hx2 : x ≤ x ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 2]
  have hxm : x ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by linarith) hJm 4
  have h1 : (2 : ℝ) ≤ 2 * x ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 2]
  have h2 : 2 * x * S.Jval ≤ 2 * m ^ 4 := by
    have hV' : (S.Jval : ℝ) ≤ m * S.L1 := by nlinarith
    have : x * S.Jval ≤ m * (m * S.L1) := mul_le_mul hJm hV' (by positivity) (by linarith)
    have hm3 : m * (m * S.L1) ≤ m ^ 4 := by
      have : m * S.L1 ≤ m * m := mul_le_mul_of_nonneg_left hL_le (by linarith)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < m) 2, pow_pos (by linarith : (0 : ℝ) < m) 3]
    nlinarith
  have hmm : m ^ 4 = 16 * S.c.C0 ^ 4 * S.L1 ^ 4 := by
    show (2 * S.c.C0 * S.L1) ^ 4 = _
    ring
  have hx3 : x ^ 3 * 2 * (1 + 2 * x) = 2 * x ^ 3 + 4 * x ^ 4 := by ring
  have hx2' : x * x ^ 2 * 2 = 2 * x ^ 3 := by ring
  nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 2]

/-- `N_fine = 1 + K_Pic (J - 1) ≤ 4 C₀² 𝔏₁²`. -/
theorem dirApproxFail_fineCount_le :
    (dirApproxFineEvalCount S.J S.J : ℝ) ≤ 4 * S.c.C0 ^ 2 * S.L1 ^ 2 := by
  have hJ1 : 1 ≤ S.J := S.one_le_J
  have hJm := S.J_le'
  have hC0 := S.c.one_le_C0
  have hL := S.one_lt_L1
  unfold dirApproxFineEvalCount
  have hle : 1 + S.J * (S.J - 1) ≤ S.J * S.J := by
    obtain ⟨n, hn⟩ : ∃ n, S.J = n + 1 := ⟨S.J - 1, by omega⟩
    rw [hn]; simp; nlinarith
  have hcast : ((1 + S.J * (S.J - 1) : ℕ) : ℝ) ≤ (S.J : ℝ) * S.J := by exact_mod_cast hle
  have hx : (0 : ℝ) ≤ S.J := by positivity
  nlinarith

/-- The coarse count is at most `256 C₀⁴ 𝔏₂` (`𝔏₁⁴ ≤ 𝔏₁⁸ ≤ 𝔏₂`). -/
theorem dirApproxFail_coarseCount_le_L2 :
    (dirApproxCoarseEvalCount S.J S.J S.J (S.Jval - 1) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
  refine S.dirApproxFail_coarseCount_le.trans ?_
  have h8 := S.L1_pow_eight_le_L2
  have hL := S.one_lt_L1
  have h4 : S.L1 ^ 4 ≤ S.L1 ^ 8 := pow_le_pow_right₀ hL.le (by norm_num)
  have hC0 : 0 ≤ 256 * S.c.C0 ^ 4 := by have := S.c.one_le_C0; positivity
  calc 256 * S.c.C0 ^ 4 * S.L1 ^ 4 ≤ 256 * S.c.C0 ^ 4 * S.L2 :=
        mul_le_mul_of_nonneg_left (h4.trans h8) hC0

/-- The fine count is at most `256 C₀⁴ 𝔏₂` as well. -/
theorem dirApproxFail_fineCount_le_L2 :
    (dirApproxFineEvalCount S.J S.J : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
  refine S.dirApproxFail_fineCount_le.trans ?_
  have h8 := S.L1_pow_eight_le_L2
  have hL := S.one_lt_L1
  have hC0 := S.c.one_le_C0
  have h2 : S.L1 ^ 2 ≤ S.L1 ^ 8 := pow_le_pow_right₀ hL.le (by norm_num)
  have hC4 : S.c.C0 ^ 2 ≤ S.c.C0 ^ 4 := pow_le_pow_right₀ hC0 (by norm_num)
  have h3 : 4 * S.c.C0 ^ 2 * S.L1 ^ 2 ≤ 4 * S.c.C0 ^ 4 * S.L1 ^ 2 := by nlinarith [sq_nonneg S.L1]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h8) (by positivity : (0 : ℝ) ≤ 4 * S.c.C0 ^ 4)]

/-- **The mixed-time term** `𝔏₂² h² ε_sc² / (a_h θ²) ≤ (𝔏₂²/(c_a θ²)) h̄ ε_sc²/η`, for `0 ≤ h` (`h ≤ h̄`,
`a_h = c_a η h̄`).  Here `θ` is the fraction of the mixed-time statistic (`θ/𝔏₂` is its tolerance). -/
theorem dirApproxFail_mixed_le {h θ ε2 : ℝ} (hh : 0 ≤ h) (hθ : 0 < θ) (hε2 : 0 ≤ ε2) :
    S.L2 ^ 2 * h ^ 2 * ε2 / (S.prec h * θ ^ 2) ≤
      (S.L2 ^ 2 / (S.c.ca * θ ^ 2)) * S.sched.barH h * ε2 / S.eta := by
  have hb := S.barH_pos' h
  have hη := S.eta_pos'
  have hca := S.c.ca_pos
  have hp : S.prec h = S.c.ca * S.eta * S.sched.barH h := rfl
  have hhb : h ≤ S.sched.barH h := S.le_barH h
  have hh2 : h ^ 2 ≤ S.sched.barH h ^ 2 := pow_le_pow_left₀ hh hhb 2
  rw [hp]
  have hL := S.L2_pos
  have e : (S.L2 ^ 2 / (S.c.ca * θ ^ 2)) * S.sched.barH h * ε2 / S.eta =
      S.L2 ^ 2 * S.sched.barH h ^ 2 * ε2 / (S.c.ca * S.eta * S.sched.barH h * θ ^ 2) := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 (by positivity)) hε2

end DirApproxSchedData

end SqrtDiffusion.Parameters
