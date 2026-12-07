import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmComp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmFail
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmNumerics
import SqrtDiffusion.Parameters.DirApproxV3KLSchedMargins
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxRhoStarWide

/-!
# End-to-end assembly of `prop:predictor-certificate` for the v3 forward KL coarse step: the hypothesis structure

`docs/implementation/T5-v3-assembly.md`.  `DirApproxV3KLAsmInputs` collects every input that is not proved from the delivered pieces; the
theorems below are proved from the pieces and these fields.  Differences from the v2 structure `DirApproxAsmInputs`: no free masses
(`δval`, `δrej`, `δmixFail` are gone: the validation stage is a flag, the false rejection mass and the KL replica term are bounded in the
statements); no `startup_cert` (proved from the forward moments); the moment constants `(c_s, K_s)`, `(c_f, K_f)` of the side family are parameters
with the explicit field `hexp_chain` (defect (e)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData

/-- The history space of the coarse step of size `h` under the schedule (forward KL program). -/
abbrev DirKLAsmΩ (S : DirApproxSchedData) (h : ℝ) : Type :=
  EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)

/-- **The parameter facts of the forward KL stage** (`lem:forward-kl-test`): the guards of `Tests.approxKLExactStatistic_close_except`, the
replica margin `8·budget² ≤ δ²` (`eq:forward-kl-parameter-margin`) and `3h ≤ τ_*(κ)`.  Proved for the schedule constants by
`schedKLParams`, `schedKLGuards`. -/
structure DirKLKLGuards (S : DirApproxSchedData) (h : ℝ) (kl : DirKLKLParams) : Prop where
  hκ : 0 < kl.κ
  hK0 : 0 ≤ kl.K0
  h3κ : 3 * h ≤ forwardMomentsTauStar kl.κ
  hc0 : 0 < kl.c0
  hD : 1 ≤ kl.D
  hrate : 0 ≤ kl.rate
  hK0' : 1 ≤ kl.C0 * kl.D
  hL : 1 ≤ kl.L
  hLD : kl.L ≤ kl.D
  hδ : 0 < kl.δ
  hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) (S.prec h) S.J kl.c0 kl.C0 kl.rate kl.D 2 kl.L) ^ 2 ≤ kl.δ ^ 2

/-- **The forward KL parameters of the schedule**: the conditioning constants of `schedMixedConsts` (`c₀ = 1/32`, `C₀ = 1`, rate `1`,
`D = 12 𝔡₂`, `L = 12 L_h`), the median and replica tolerances `η = δ = ϑ/𝔏₂`, and the starting moment `(κ, K₀)` with the raw cache accuracy `d₁`. -/
def schedKLParams (S : DirApproxSchedData) (h ϑ κ K0 d1 : ℝ) : DirKLKLParams where
  c0 := 1 / 32
  C0 := 1
  rate := 1
  D := 12 * S.d2
  L := 12 * S.tol h
  κ := κ
  K0 := K0
  d1 := d1
  η := ϑ / S.L2
  δ := ϑ / S.L2

/-- The guards of the forward KL stage hold for `schedKLParams`, given `ϑ` (`DirApproxV3KLFraction`), the starting moment and `3h ≤ τ_*(κ)`. -/
theorem schedKLGuards (S : DirApproxSchedData) {h ϑ κ K0 d1 : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hϑ : DirApproxV3KLFraction S ϑ) (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hκL : 12 ≤ κ * S.L2) :
    DirKLKLGuards S h (schedKLParams S h ϑ κ K0 d1) := by
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  have hL2 := S.L2_pos
  exact
    { hκ := hκ
      hK0 := hK0
      h3κ := S.three_h_le_tauStar hhi hκ hκL
      hc0 := by norm_num [schedKLParams]
      hD := by show (1 : ℝ) ≤ 12 * S.d2; linarith
      hrate := by norm_num [schedKLParams]
      hK0' := by show (1 : ℝ) ≤ 1 * (12 * S.d2); linarith
      hL := by show (1 : ℝ) ≤ 12 * S.tol h; linarith
      hLD := by show 12 * S.tol h ≤ 12 * S.d2; linarith
      hδ := div_pos hϑ.pos hL2
      hB := S.klBudget_chebyshev hlo hhi hϑ }

/-- **The (ii) inputs of the structure** (`prop:predictor-certificate` (ii)): the score error assumption, the query times, the domination of every
evaluation on the retained events, and the pre-draw hypotheses of `lem:forward-kl-score`; none derived (tag (b)). -/
structure DirApproxV3KLFailInputs (S : DirApproxSchedData) (h : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (kl : DirKLKLParams) where
  /-- the density-ratio retention events of `lem:gaussian-query` (the domination holds on them only) -/
  RetAll : Set (DirKLAsmΩ S h)
  umax : ℝ
  εsc : ℝ
  hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc
  hu : ∀ e : DirApproxV3KLEval (schedParams S h),
    dirApproxV3KLEvalTime (schedParams S h).a
      (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e ≤ umax
  Cd : ℝ
  hCd : 0 ≤ Cd
  hdom : ∀ e : DirApproxV3KLEval (schedParams S h),
    Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
      (dirKLAsmRetainedE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score k kn kv
        (S.Ec h) kl RetAll e)
      (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e) ≤
    ENNReal.ofReal Cd • Channel.outputLaw prior
      (dirApproxV3KLEvalTime (schedParams S h).a
        (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
  /-- the replica data (`KLScoreHyp`) -/
  L : ℝ
  c : ℝ
  Cn : ℝ
  traceBudget : ℝ
  Bδ : ℝ
  ϑ : ℝ
  hL : 0 < L
  hc0 : 0 < c
  hCn : 0 ≤ Cn
  hT : 0 ≤ traceBudget
  hB : 0 ≤ Bδ
  hϑ : 0 < ϑ
  hη : kl.η = ϑ / S.L2
  barX : Fin (S.J + 2) → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)
  hb : ∀ j, Measurable (barX j)
  hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
    Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX
  hRet : ∀ q ∈ RetAll, (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
    Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
      (fun z => dirApproxV3Cache score s z) barX

/-- **The hypothesis structure of the end-to-end assembly** (`docs/implementation/T5-v3-assembly.md`, Section 2).  Tags in the documentation:
(a) proved by a delivered theorem under further hypotheses, (b) open obstruction. -/
structure DirApproxV3KLAsmInputs (S : DirApproxSchedData) (h : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (N : ℕ) where
  /-- ambient (routine) -/
  hNJ : S.J = N + 1
  hscore : Measurable (Function.uncurry score)
  hmu : μ ≤ Channel.outputLaw prior s
  hcρJ : S.A.cRho ≤ ((N + 1 : ℕ) : ℝ) / 20
  /-- (b) the Gaussian constants of the second moment stages, the moment exponents and levels, the guards -/
  k : DirKLConsts
  hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks
  hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf
  hkc : k.cCov = S.X.cCov
  hstart_exp : 1 / 32 ≤ k.cs ∧ k.Ks ≤ 16 * S.d1
  /-- **(e) the exponent hypothesis of the exponent-`1/32` consumer chain.**  Not discharged by any supplier: the forward moments give
  an exponent `< 1/32` (`T5-v3-moments.md`).  The supplier is the exponent-generic chain (other agent). -/
  hexp_chain : 1 / 32 ≤ k.cf ∧ k.Kf ≤ 16 * S.d1
  /-- (b) constants of the Picard node stage and validation stage; no `schedNodeConsts` yet -/
  kn : DirKLNodeConsts
  kv : DirKLNodeConsts
  hGn : DirKLNodeGuards (schedParams S h) kn
  hGv : DirKLNodeGuards (schedParams S h) kv
  hknc : kn.cCov = S.X.cCov
  hkvc : kv.cCov = S.X.cCov
  hκn : 0 ≤ kn.κp
  hcn0 : 0 < kn.c
  hcn : kn.c ≤ 1 / 2880
  hκv : 0 ≤ kv.κp
  hcv0 : 0 < kv.c
  hcv : kv.c ≤ 1 / 2880
  hKn : 3 * ((1 / 240) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (N + 1) S.L2)
        (coarseTrajectoryDelta (N + 1) S.L2 h (S.tol h) S.X.Cstar) (S.Ec h)) +
      (S.Ec h + 4 * dirWireDataBound N S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2 ≤ kn.K
  hKv : 3 * ((1 / 240) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (N + 1) S.L2)
        (coarseTrajectoryDelta (N + 1) S.L2 h (S.tol h) S.X.Cstar) (S.Ec h)) +
      (S.Ec h + 4 * dirWireDataBound N S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2 ≤ kv.K
  hεnB : dirKLNodeBoundAt (schedParams S h) kn (632 * (12 * S.tol h)) ≤ S.epsN h
  hεv : dirKLNodeBoundAt (schedParams S h) kv (632 * (12 * S.tol h)) ≤ S.epsN h
  /-- the prescribed errors of the evaluations are at least `c_cov √a_h L_h` (the cache threshold `E_c`) -/
  hEcK : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ S.Ec h
  /-- (b) scalar guards of `lem:shift` at `D = (56/3) h ε_n` -/
  Rs : ℝ
  hK1 : 1 ≤ kn.K
  hRs : 0 ≤ Rs
  hKR : kn.K ≤ Rs ^ 2
  hradius : kn.K + 1 + Real.log (4 / kn.c) ≤ kn.c * Rs ^ 2 / 2
  hD : 56 / 3 * h * S.epsN h * Rs ≤ min (Real.log 2) (eulerTiltCommonRadius kn.c)
  hDq : (56 / 3 * h * S.epsN h) ^ 2 / kn.c ≤ 1
  hκL : 4 * h * (3 * max 1 (632 * (12 * S.tol h))) ≤ 1 / 4
  hh2 : h ≤ 1 / 2
  /-- (a) the forward KL stage: parameters and guards (proved for `schedKLParams`), the certificate level `k₀ ≤ j₀` -/
  kl : DirKLKLParams
  hkl : DirKLKLGuards S h kl
  hk0 : kl.k0 (schedParams S h) h ≤ S.j0 h
  /-- (a) positivity of the number of probe pairs (derivable from `SchedGuards.momGuards`) -/
  hJc : 0 < (schedParams S h).Jcov
  /-- (b) item (ii) -/
  fail : DirApproxV3KLFailInputs S h prior μ s score k kn kv kl


section Theorems

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ}

/-- `0 < N` from `S.J = N + 1` and `2 ≤ J`. -/
theorem dirKL_hN (A : DirApproxV3KLAsmInputs S h prior μ s score N) : 0 < N := by
  have h2 : 2 ≤ S.J := S.sched.common.two_le_J
  have := A.hNJ
  omega

/-- **The induction output at the schedule** (`dirKL_rounds_of_good` with the margins of `eq:schedule`): on a history before the first
exception at which every decision is `true`. -/
theorem dirKLAsm_rounds_sched (A : DirApproxV3KLAsmInputs S h prior μ s score N) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ) :
    DirKLRoundsOut prior (dirKL_hN S prior μ s score A) S.L2 S.d1 h (schedParams S h).L (schedParams S h).Cstar
      S.A.cRho s (S.Ec h) (S.epsN h) (schedParams S h).K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  have hN := dirKL_hN S prior μ s score A
  have p : CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  obtain ⟨hEc, hδ, hrate⟩ := S.margins hlo hhi
  rw [A.hNJ] at hδ hrate
  have hρ : (schedParams S h).ρ = rhoJ S.A.cRho (N + 1) := by
    show Predictor.rhoJ S.A.cRho S.J = _
    rw [A.hNJ]
  have hrate' : A.kl.k0 (schedParams S h) h + 6 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h)
      (S.epsN h) * Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤ 4 / S.L2 := by
    have := A.hk0
    linarith
  exact dirKL_rounds_of_good prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h) (schedParams_Nval_pos S h) p
    S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ hρ S.X.κ_le score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl A.hstart_exp
    A.hexp_chain A.hκn A.hcn0 A.hcn q hgood hall hEc hδ hrate' (S.epsN_nonneg h) A.hKn A.hεnB


/-- **Item (i) of `prop:predictor-certificate`, assembled for the executed coarse step under `eq:schedule`** (deterministic, on a history
before the first exception at which every decision is `true`): the output of the induction (`T_0`, `T_j`, nodal errors `≤ ε_n`, data bound), the
cache error, the posterior bounds `‖C_u(Z^P(u))‖_F ≤ 632·12 L_h` and the exponential moment bound along the stored candidate
`Z^P = Z^{[K_Pic]}` at every `u ∈ [s, s+h]` (panels: `dirWire_node_moment`; startup interval: *proved* from the forward moments), and the closeness of
the computed to the exact-score iterates with the Lipschitz bound.  The residual bound `eq:predictor-bounds` is `dirKLAsm_residual_sched`. -/
theorem dirKLAsm_certificates_sched (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ) :
    DirKLRoundsOut prior (dirKL_hN S prior μ s score A) S.L2 S.d1 h (schedParams S h).L (schedParams S h).Cstar
      S.A.cRho s (S.Ec h) (S.epsN h) (schedParams S h).K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2)) ∧
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
    (∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K u) A.kn.c A.kn.K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h
        score q.1 (dirApproxV3KLToSeeds q.2) (schedParams S h).K u))) ≤ 632 * (12 * S.tol h)) ∧
    (∀ kk ≤ (schedParams S h).K, ∀ u ∈ Icc s (s + h),
      ‖dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
        directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
          (Channel.posteriorMean prior) kk u‖ ≤ 56 / 3 * h * S.epsN h) ∧
    (∀ kk ≤ (schedParams S h).K, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) kk u) -
          Channel.posteriorMean prior u (directCoarsePicard (schedParams_two_le_J S h) s h q.1
            (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) kk u)‖ ≤
        3 * max 1 (632 * (12 * S.tol h)) *
          ‖dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
            directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
              (Channel.posteriorMean prior) kk u‖) := by
  have hN := dirKL_hN S prior μ s score A
  have p : CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  obtain ⟨hEc, hδ, hrate⟩ := S.margins hlo hhi
  rw [A.hNJ] at hδ hrate
  have hρ : (schedParams S h).ρ = rhoJ S.A.cRho (N + 1) := by
    show Predictor.rhoJ S.A.cRho S.J = _
    rw [A.hNJ]
  have hrate' : A.kl.k0 (schedParams S h) h + 6 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h)
      (S.epsN h) * Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤ 4 / S.L2 := by
    have := A.hk0
    linarith
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨ht, hΔ, -⟩ := S.startup_margins hh hhi
  rw [A.hNJ] at ht hΔ
  have := dirKLAsm_certificates prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ hρ S.X.κ_le score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl A.hstart_exp
    A.hexp_chain A.hκn A.hcn0 A.hcn q hgood hall hEc hδ hrate' (S.epsN_nonneg h)
    (S.Ec_le_epsN hB.Kest_ge hhi) A.hKn A.hεnB (S.sched.common.one_lt_d1.le) ht hΔ A.hh2 A.hK1 A.hRs
    A.hKR A.hradius A.hD A.hDq A.hκL
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩


/-- **The first bound of `eq:predictor-bounds` at the schedule** (`dirKLAsm_residual` with the numerics of `eq:schedule`: startup margins,
`hgrid_coarse`, the residual validation constants).  Coarse intervals `h_f < h ≤ h_c`.  Needs `hX : DirApproxCompExtra S.c`.  The validation
estimate errors are derived (no field `val_acc`). -/
theorem dirKLAsm_residual_sched (A : DirApproxV3KLAsmInputs S h prior μ s score N) (hF : S.hF < h) (hhi : h ≤ S.hC)
    (hB : DirApproxCompBounds S.A) (hX : DirApproxCompExtra S.c) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ)
    (hres : dirApproxV3KLResidualDecision (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
      score q.1 (dirApproxV3KLToSeeds q.2) = true) :
    (∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K) d (directCoarsePanel (N + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K t)‖ ≤ S.eps h) := by
  have hlo : S.hF ≤ h := hF.le
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hN := dirKL_hN S prior μ s score A
  have hrounds := dirKLAsm_rounds_sched S prior μ s score A hlo hhi q hgood hall
  have hside := dirKLAsm_side_of_good prior hgood hall
  have hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h := (hside .cache).2
  have p : CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  obtain ⟨hEc, -, -⟩ := S.margins hlo hhi
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hlocS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
    (((hside .startCov).1.1).mono A.hstart_exp.1).mono_budget A.hstart_exp.2
  obtain ⟨ht, hΔ, hεst⟩ := S.startup_margins hh hhi
  have hJN : S.J = N + 1 := A.hNJ
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hgrid := S.hgrid_coarse hX hh hF hhi
  have hCL : 1 ≤ S.A.CL * Real.log (((schedParams S h).Nval : ℝ) + 1) := by
    rw [hNvcast]; exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  have hest : S.epsN h ≤ S.eps h / (S.A.Cest * Real.log (((schedParams S h).Nval : ℝ) + 1)) := by
    rw [hNvcast]; exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  rw [hJN] at ht hΔ hεst hgrid
  exact (dirKLAsm_residual prior hN (schedParams S h) hJN (schedParams_two_le_J S h) (schedParams_Nval_pos S h) p
    S.X.Cstar_ge S.A.cRho_pos S.A.cRho_le_one A.hcρJ (S.sched.epsilon_pos h)
    (by have := S.sched.common.two_le_J; show 0 < S.J; omega) rfl score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl
    (S.epsN_nonneg h) q hgood hall hres hrounds hcache hEc' A.hκv A.hcv0 A.hcv A.hKv A.hεv
    (D := 16 * S.d1) (by have := S.sched.common.one_lt_d1; linarith) hlocS ht hΔ hεst le_rfl S.A.Cgrid_ge hCL
    S.A.Cest_ge (by rw [← hNvcast] at hgrid; exact hgrid) hest).1


/-- **Item (iii) of `prop:predictor-certificate`, assembled for the executed coarse step under `eq:schedule`.**  For every history `q` before
the first exception, outside the false rejection events of the second moment tests (`hrej`) and of the forward KL test (`hrejKL`), under the
comparison hypotheses at the computed points (`hCS`: `‖C_s(z)‖_F ≤ κL/4`; `hAE`: `|A|_F ≤ κL/20` at every Euler quadrature point; `hAA` at
every executed auxiliary point; `hKLc`: the forward KL `KL(ν_{s,z}‖ν_{s+3h,Z^E(u_+)}) ≤ c₀'` at the computed Euler look-ahead point) and the exact-score
residual `hexact` (the wide residual: `schedComp_hexact_wide`), the program accepts: every slot decision (strong induction on the slots,
`dirKL_all_decisions`), then the induction (`dirKLAsm_rounds_sched`), `hLip` (`dirKLAsm_certificates_sched`), the validation accuracy (derived), and the
residual test (`dirKL_residualDecision_of_good`). -/
theorem dirKLAsm_completeness (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s q.1)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    (hAE : ∀ l : Fin ((schedParams S h).J + 1),
      Tests.approxMomTarget prior s (dirApproxV3KLScale (schedParams S h) h l.succ) (dirApproxV3Cache score s q.1)
        (dirApproxV3KLPoint (schedParams S h) h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    (hAA : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1)
        (dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp) ≤ (schedParams S h).κmom * (schedParams S h).L / 20)
    (hKLc : Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0') {r : ℝ}
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hcomp : ∀ σ, q ∈ dirKLCompSet prior (schedParams S h) (schedParams_two_le_J S h) s h score σ := by
    intro σ
    cases σ with
    | cache => exact mem_univ _
    | startCov => exact hCS
    | eulerCov l => exact hAE l
    | node kk i j => exact mem_univ _
    | auxCov kk pp => exact hAA kk pp
    | validation i j => exact mem_univ _
  have hall := dirKL_all_decisions prior q hgood hrej hrejKL hcomp hKLc
  have hrounds := dirKLAsm_rounds_sched S prior μ s score A hlo hhi q hgood hall
  have hcert := dirKLAsm_certificates_sched S prior μ s score hB A hlo hhi q hgood hall
  have hN := dirKL_hN S prior μ s score A
  have p : CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  obtain ⟨hEc, -, -⟩ := S.margins hlo hhi
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hL0 : 0 ≤ 3 * max 1 (632 * (12 * S.tol h)) := by positivity
  have hLle : 3 * max 1 (632 * (12 * S.tol h)) ≤ 23000 * S.tol h := by
    have ht1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have : max 1 (632 * (12 * S.tol h)) = 632 * (12 * S.tol h) := max_eq_right (by linarith)
    rw [this]; linarith
  have hhL := S.h_mul_L_le_small' hh hLle
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hCL : 1 ≤ S.A.CL * Real.log (((schedParams S h).Nval : ℝ) + 1) := by
    rw [hNvcast]; exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  have hest : S.epsN h ≤ S.eps h / (S.A.Cest * Real.log (((schedParams S h).Nval : ℝ) + 1)) := by
    rw [hNvcast]; exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  have hsum := S.hsum_of_prefactor' hB (N := S.J - 1) (Nv := (schedParams S h).Nval)
    (by have h2 : 2 ≤ S.J := S.sched.common.two_le_J; omega)
    (by have h2 : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval; show S.Jval - 1 + 1 = S.Jval; omega) hh hhi hL0 hhL hr
  have hres := dirKL_residualDecision_of_good prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ rfl score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl
    (S.epsN_nonneg h) A.hNJ q hgood hall hrounds (hcert.2.1.trans (S.Ec_le_epsN hB.Kest_ge hhi)) hcert.2.1 hEc' A.hκv
    A.hcv0 A.hcv A.hKv A.hεv hL0 hcert.2.2.2.2 (by linarith) hh hexact (S.sched.epsilon_pos h) hCL S.A.Cest_ge hest hsum
  rw [dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) (S.prec_pos h)]
  exact ⟨hall, hres⟩


/-- **Item (iii) with the wide residual** (`lem:wide-residual`): the exact-score residual hypothesis `hexact` of `dirKLAsm_completeness` is *derived* from the
record-free wide certificates `WideCert` (`ρ_* = 1.04` exact-score certificates and the starting moment) by `schedComp_hexact_wide`. -/
theorem dirKLAsm_completeness_wide (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s q.1)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    (hAE : ∀ l : Fin ((schedParams S h).J + 1),
      Tests.approxMomTarget prior s (dirApproxV3KLScale (schedParams S h) h l.succ) (dirApproxV3Cache score s q.1)
        (dirApproxV3KLPoint (schedParams S h) h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    (hAA : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1)
        (dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp) ≤ (schedParams S h).κmom * (schedParams S h).L / 20)
    (hKLc : Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0')
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness S prior μ s score hB A hlo hhi q hgood hrej hrejKL hCS hAE hAA hKLc le_rfl
    (schedComp_hexact_wide S prior s h q.1 hlo hhi hg)

/-- **The localization failure at the starting point has mass at most `e^{-p}`**: with the starting moment `(c_s, K_s) = (1/32, 16 (d_* + p))` of
the side family, the histories violating the starting moment lie over `{z | NominalMomentBad}`, which has `q_s`-mass at most `e^{-p}`
(`nominalMoment_source_bad_measure_le`); `μ ≤ q_s`. -/
theorem dirKL_startLoc_failure_le (A : DirApproxV3KLAsmInputs S h prior μ s score N) [IsFiniteMeasure μ]
    {δ dstar p : ℝ} (hδ : 0 < δ) (hu : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) δ prior.support ≤ dstar) (hp : 0 ≤ p)
    (hcs : A.k.cs = 1 / 32) (hKs : A.k.Ks = 16 * (dstar + p)) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k A.kl .startCov)ᶜ ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  have hsub : (dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k A.kl .startCov)ᶜ ⊆
      Prod.fst ⁻¹' {x | NominalMomentBad prior s x (16 * (dstar + p))} := by
    intro q hq
    simp only [dirKLAsmLoc, mem_compl_iff, mem_ofPred_eq, hcs, hKs] at hq
    exact hq
  refine (measure_mono hsub).trans ?_
  have e : (Prod.fst ⁻¹' {x | NominalMomentBad prior s x (16 * (dstar + p))} :
      Set (DirKLAsmΩ S h)) = {x | NominalMomentBad prior s x (16 * (dstar + p))} ×ˢ
        (univ : Set (DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))) := by
    ext q; simp
  rw [e, Measure.prod_prod, measure_univ, mul_one]
  exact (Measure.le_iff'.1 A.hmu _).trans (nominalMoment_source_bad_measure_le prior hδ hu hd hp)

/-- **`prop:predictor-certificate` for the coarse step of the forward KL program: the probabilistic package.**  For `A : DirApproxV3KLAsmInputs`:

* (0) the false acceptance events (second moment slots, Picard nodes, validation nodes, forward KL test) have total mass at most
  `μ(univ)(∑_σ budget σ + ∑ node budgets + ∑ validation budgets + exp(−9J_cov/32))`;
* (0') the false rejection events of the second moment tests have mass at most `μ(univ) ∑_σ budget σ`, and the false rejection of the forward KL test
  (forward KL `≤ c₀'` with the margin `hmargin`) at most `μ(univ) exp(−9J_cov/32)`;
* (ii) the weighted first prescribed-score failure (cache, probes, nodes, validation estimates, and the KL median), on the retention event.

The per-history statements are `dirKLAsm_certificates_sched`, `dirKLAsm_residual_sched` (item (i)) and `dirKLAsm_completeness` (item (iii)), all on histories
before the first exception (`dirKLAsmGood`), whose complement is decomposed by `dirKLAsm_not_good_exc`.  Not bounded: the localization failure at the forward
points, the anchor accuracy failures at the auxiliary, node and validation points, and `RetAllᶜ` (the density-ratio exceptional probability); see the documentation. -/
theorem dirKL_predictorCertificate_coarse [IsFiniteMeasure μ] (A : DirApproxV3KLAsmInputs S h prior μ s score N)
    (hF : S.hF < h) (hhi : h ≤ S.hC) {c0' : ℝ}
    (hmargin : 2 * c0' + Tests.klDyadicUpper A.kl.κ A.kl.K0 A.kl.d1 h (schedParams S h).J + (A.kl.δ + A.kl.η) ≤
      (schedParams S h).κmix * (schedParams S h).ℓmix) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
          dirKLAsmFlag prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
            A.k A.kn A.kv (S.Ec h) A.kl σ) ≤
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) A.k σ + dirKLNodeBudgetSum (schedParams S h) A.kn +
        dirKLValBudgetSum (schedParams S h) A.kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) ∧
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
          dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ) ≤
      μ univ * ∑ σ, dirKLStageBudget (schedParams S h) A.k σ ∧
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0') ≤
      μ univ * ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32))) ∧
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        ((⋃ σ, dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
            A.k A.kn A.kv (S.Ec h) A.kl σ ∩
            dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k A.kl σ ∩
            dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
              A.k A.kn A.kv σ ∩
            (dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
              A.k A.kn A.kv (S.Ec h) A.kl σ)ᶜ) ∩ A.fail.RetAll) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * A.fail.Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        A.fail.εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (A.fail.Cn * Real.exp (1 + A.fail.c / (2 * A.fail.L) +
          A.fail.traceBudget / 2)) * (1 + A.fail.Bδ) * (S.L2 ^ 2 / (S.c.ca * A.fail.ϑ ^ 2)))) *
        S.sched.barH h * A.fail.εsc ^ 2 / S.eta) := by
  have hlo : S.hF ≤ h := hF.le
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3 := S.three_h_le_log_two hlo hhi
  have hJ1 : 1 ≤ (schedParams S h).J := S.sched.common.J_pos
  have ha := S.prec_pos h
  have hkl := A.hkl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dirKLAsm_union_flag_le (prior := prior) (hJ := schedParams_two_le_J S h) (hNv := schedParams_Nval_pos S h)
      (s := s) (h := h) (score := score) (Ec := S.Ec h) A.hGs A.hGf A.hGn A.hGv A.hscore hh.le h3 hkl.hκ hkl.hK0 hkl.h3κ
      hJ1 ha hkl.hc0 hkl.hD hkl.hrate hkl.hK0' hkl.hL hkl.hLD hkl.hδ hkl.hB μ
  · exact dirKL_union_rej_le (prior := prior) (hJ := schedParams_two_le_J S h) (s := s) (h := h) (score := score)
      (Ec := S.Ec h) A.hGs A.hGf A.hscore hh.le h3 μ
  · exact dirKL_klRej_measure_le (prior := prior) A.hscore hh.le h3 hkl.hκ hkl.hK0 hkl.h3κ hJ1 ha hkl.hc0 hkl.hD hkl.hrate hkl.hK0'
      hkl.hL hkl.hLD hkl.hδ hkl.hB hmargin μ
  · exact dirKLAsm_firstScoreFailure S hh.le h3 (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score
      A.hscore s A.k A.kn A.kv (S.Ec h) A.kl A.hkc A.hknc A.hkvc A.hEcK A.fail.RetAll A.fail.umax A.fail.εsc A.fail.hass
      A.fail.hu A.fail.hCd A.fail.hdom A.fail.L A.fail.c A.fail.Cn A.fail.traceBudget A.fail.Bδ A.fail.ϑ A.fail.hL
      A.fail.hc0 A.fail.hCn A.fail.hT A.fail.hB A.fail.hϑ A.fail.hη A.fail.barX A.fail.hb A.fail.hyp A.fail.hRet

end Theorems

end SqrtDiffusion.Algorithm.DirectApprox
