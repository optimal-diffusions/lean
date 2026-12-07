import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsSup

/-!
# The certified sets of the exact-score comparison, by rows, and the supplied comparison families

`docs/implementation/T5-v3-dom-wire-cls.md`.

**Where the manuscript gets the comparison domination at a general starting-point set.**  In `predictor_exact_scores.tex`
(Appendix "query-distribution control") the restricted measure of starting points is `μ_s(A) = E[w(Z_s) 1_{Z_s ∈ A}]`, `0 ≤ w ≤ 1`, where
`w(z)` is the conditional probability that the step is reached and that *the posterior certificates required through the preceding iterate*
hold, together with the starting moment bound `eq:local-moments`.  `prop:approximate-exact-counterpart`(a) (and `prop:exact-score`(a)) states
`μ_s({z : x(z) ∈ A}) ≲ q_u(A)` at each new nominal point *before* the test at that point, from the certificates for the *preceding* iterate only.
For approximate scores the certificates are not assumed: they are supplied by the accepted tests (soundness, `prop:predictor-certificate`)
on the retained histories.  Hence the certified set is **not one set**:

* the Euler points (the quadrature probes of the forward KL test and the nodes of round `0`, which lie on the Euler curve) are dominated from the *starting
  certificates only* (`lem:euler-density`; `dirApproxR0_eulerMap_domination`): the set `dirKLStartSet` (`R0Start`), which contains every starting point accepted by the starting test;
* the auxiliary points of row `k` and the candidate values `Z^{[k+1],⋆}` need `RhoGood … m` for the rows `m` below them (`ExpG.RhoGood … m`: starting point, Euler look-ahead point,
  auxiliary points of the first `m` rows; `rhoJ_comparison_domination` accepts auxiliary points of rows `k ≤ m` and candidate values for `k ≤ m`).

Only at the last coarse scale `h_f < h ≤ 2 h_f` (`lem:last-coarse-acceptance`) do all certificates follow from the starting moment event, so that one set serves for every row
(`lastCoarse_rhoGood_exp_gen`, `DirKLCertSet.ofLastCoarse`).

* `dirKLRow`: the number `m` of rows whose certificates the domination at the evaluation `e` consumes (`k - 1` for the
  Picard nodes of round `k ≥ 1`; `k` for the auxiliary points of row `k`; `K_Pic - 1` for the validation nodes; `0`, unused, otherwise); `dirKLLate`: the evaluations that need them.
* `DirKLRowCerts`: **one of two hypotheses (with the retention clause `DirKLRowRetained`; on its own it is vacuous, `T_m = ∅`) supplied by the manuscript's virtual construction / soundness**: measurable sets `T_m` of starting points with
  `RhoGood ϑ … z m` on `T_m` (`prop:approximate-exact-counterpart`'s hypotheses on the starting point).
* `dirKLSsetRows`: the certified set of every evaluation (`univ` for the cache and the starting probes, `dirKLStartSet` for the Euler class, `T_{row e}` for the late evaluations).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.RhoJ.ExpG (RhoGood)
universe u

section Row

/-- **The number of certified rows consumed by the domination at the evaluation `e`.** -/
def dirKLRow (P : DirApproxParams) : DirApproxV3KLEval P → ℕ
  | ⟨.cache, _⟩ => 0
  | ⟨.startCov, _⟩ => 0
  | ⟨.eulerCov _, _⟩ => 0
  | ⟨.node kk _ _, _⟩ => kk.val - 1
  | ⟨.auxCov kk _, _⟩ => kk.val
  | ⟨.validation _ _, _⟩ => P.K - 1

theorem dirKLRow_le (S : DirApproxSchedData) (h : ℝ) (e : DirApproxV3KLEval (schedParams S h)) :
    dirKLRow (schedParams S h) e ≤ S.J := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact Nat.zero_le _
  | startCov => exact Nat.zero_le _
  | eulerCov l => exact Nat.zero_le _
  | node kk i' j => show kk.val - 1 ≤ S.J; have := kk.2; change kk.val < S.J at this; omega
  | auxCov kk pt => show kk.val ≤ S.J; have := kk.2; change kk.val < S.J at this; omega
  | validation i' j => show S.J - 1 ≤ S.J; omega

variable {ι : Type u} [Fintype ι]

/-- Whether the domination at the evaluation `e` consumes the certificates of the exact-score iteration (`RhoGood`): the auxiliary points, the Picard nodes of
round `k ≥ 1` and the validation nodes.  The starting probes, the Euler points and the nodes of round `0` (the Euler curve) use the starting certificates only. -/
def dirKLLate (P : DirApproxParams) : DirApproxV3KLEval P → Prop
  | ⟨.cache, _⟩ => False
  | ⟨.startCov, _⟩ => False
  | ⟨.eulerCov _, _⟩ => False
  | ⟨.node kk _ _, _⟩ => 0 < kk.val
  | ⟨.auxCov _ _, _⟩ => True
  | ⟨.validation _ _, _⟩ => True

/-- **The certified set of the starting certificates** `R0Start` (the exponential moment bound `(1/32, 16 d₁)` and `|C_s(z)|_F ≤ 12 L_h`): it carries the Euler points and the
nodes of round `0` (`dirApproxR0_eulerMap_domination`, `lem:euler-density`, from the starting certificates alone), and contains every starting point accepted by the starting
test (`dirKLStartSet_of_cert`, since `3 κ ≤ 12`). -/
def dirKLStartSet (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | R0Start prior s (S.tol h) S.d1 z}

theorem measurableSet_dirKLStartSet (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (s : ℝ) : MeasurableSet (dirKLStartSet S h prior s) := by
  have h1 := RetainedComparison.approxAsm_measurableSet_expMoment prior s (16 * S.d1) (x := id) measurable_id
  have h2 : MeasurableSet {z : EuclideanSpace ℝ ι |
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * S.tol h} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s (x := id) measurable_id) measurable_const
  exact h1.inter h2

/-- The starting event and the covariance bound `3 κ L_h` of the starting test imply `R0Start`. -/
theorem dirKLStartSet_of_cert (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (s : ℝ) {z : EuclideanSpace ℝ ι}
    (h1 : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (h2 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (S.X.κ * S.tol h)) :
    z ∈ dirKLStartSet S h prior s := by
  refine ⟨h1, h2.trans ?_⟩
  have hκ := S.X.κ_le
  have ht := S.tol_pos h
  nlinarith

/-- The certified set of the evaluation `e`: `univ` for the cache and the starting probes (`T = id`, dominated by `μ ≤ q_s` without any certificate),
the set of starting certificates `T₀ = R0Start` for the Euler points and the nodes of round `0`, and `T_{row e}` for the late evaluations. -/
def dirKLSsetRows (P : DirApproxParams) (T0 : Set (EuclideanSpace ℝ ι)) (Sm : ℕ → Set (EuclideanSpace ℝ ι)) :
    DirApproxV3KLEval P → Set (EuclideanSpace ℝ ι)
  | ⟨.cache, _⟩ => univ
  | ⟨.startCov, _⟩ => univ
  | ⟨.eulerCov _, _⟩ => T0
  | ⟨.node kk _ _, _⟩ => if kk.val = 0 then T0 else Sm (kk.val - 1)
  | ⟨.auxCov kk _, _⟩ => Sm kk.val
  | ⟨.validation _ _, _⟩ => Sm (P.K - 1)

theorem measurableSet_dirKLSsetRows (P : DirApproxParams) {T0 : Set (EuclideanSpace ℝ ι)} (hT0 : MeasurableSet T0)
    {Sm : ℕ → Set (EuclideanSpace ℝ ι)}
    (hSm : ∀ m, MeasurableSet (Sm m)) (e : DirApproxV3KLEval P) : MeasurableSet (dirKLSsetRows P T0 Sm e) := by
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact MeasurableSet.univ
  | startCov => exact MeasurableSet.univ
  | eulerCov l => exact hT0
  | node kk i' j => exact (by by_cases hk : kk.val = 0 <;> simp [dirKLSsetRows, hk, hT0, hSm])
  | auxCov kk pt => exact hSm _
  | validation i' j => exact hSm _

end Row

section Certs

variable {ι : Type u} [Fintype ι]
variable (S : DirApproxSchedData) (h : ℝ) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s ϑ : ℝ)

/-- **The certified sets by rows** (the hypothesis of the exact-score comparison supplied by the manuscript).  `set m` is a measurable set of starting
points `z` carrying the certificates `RhoGood ϑ … z m` of the exact-score comparison construction at `ρ_J` (`prop:approximate-exact-counterpart`: the
exponential moment bound `eq:exp-moment` and the covariance bound at the starting point; covariance, mean displacement, forward KL and
exponential moment at the Euler look-ahead point; the covariance and mean-offset certificates and the exponential moment at the auxiliary points of the
first `m` rows).  On approximate scores these are produced on the retained histories by soundness of the accepted tests
(`prop:predictor-certificate`, via `lem:propagation`); for exact scores by the virtual tests; at the last coarse scale by
`lem:last-coarse-acceptance` from the starting moment event (`DirKLCertSet.ofLastCoarse`).  `ϑ ∈ [thetaLo, 1/32]` is the exponent of the exponential
moment bound of the chain. -/
structure DirKLRowCerts where
  set : ℕ → Set (EuclideanSpace ℝ ι)
  meas : ∀ m, MeasurableSet (set m)
  good : ∀ m, m ≤ S.J → ∀ z ∈ set m,
    RhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m
  theta_lo : RhoJ.ExpG.thetaLo ≤ ϑ
  theta_hi : ϑ ≤ 1 / 32

end Certs

section Hnom

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The absolute domination constant of the candidate values (Picard nodes and validation nodes). -/
def dirKLCandConst (S : DirApproxSchedData) : ℝ :=
  Real.exp (1 + 624 * interpolationRemainderConstant 2 * (S.c.C0 + 1) ^ 4)

theorem exp_one_le_dirKLCandConst (S : DirApproxSchedData) : Real.exp 1 ≤ dirKLCandConst S := by
  unfold dirKLCandConst
  refine Real.exp_le_exp.mpr ?_
  have h1 := interpolationRemainderConstant_two_ge_134
  have h2 : 0 ≤ S.c.C0 := by linarith [S.c.one_le_C0]
  have h3 : 0 ≤ (S.c.C0 + 1) ^ 4 := by positivity
  nlinarith

theorem exp_three_halves_le_dirKLCandConst (S : DirApproxSchedData) : Real.exp (3 / 2) ≤ dirKLCandConst S := by
  unfold dirKLCandConst
  refine Real.exp_le_exp.mpr ?_
  have h1 := interpolationRemainderConstant_two_ge_134
  have h3 : 0 ≤ (S.c.C0 + 1) ^ 4 := by positivity
  have h4 : 1 ≤ (S.c.C0 + 1) ^ 4 := by
    have h2 : 0 ≤ S.c.C0 := by linarith [S.c.one_le_C0]
    exact one_le_pow₀ (by linarith)
  nlinarith

theorem smul_outputLaw_mono {C C' : ℝ} (hC : C ≤ C') {ν μ' : Measure (EuclideanSpace ℝ ι)}
    (h : μ' ≤ ENNReal.ofReal C • ν) : μ' ≤ ENNReal.ofReal C' • ν := by
  refine h.trans ?_
  refine Measure.le_iff.2 fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _

end Hnom

end SqrtDiffusion.Algorithm.DirectApprox
