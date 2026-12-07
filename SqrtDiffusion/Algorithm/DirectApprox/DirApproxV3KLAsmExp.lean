import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsm
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpComp
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.RowInduction
import SqrtDiffusion.ExpG.Parameters.DirectCoarseResidualBudget

/-!
# End-to-end assembly (v3, forward KL) at the exponent `ϑ`: the hypothesis `hexp_chain` discharged by the exponent-generic chain

`docs/implementation/T5-v3-assembly-exp.md`.  `DirApproxV3KLAsmExpInputs` is the structure `DirApproxV3KLAsmInputs` of `DirApproxV3KLAsm.lean` with the
exponent-`1/32` field `hexp_chain` replaced by the `ϑ`-version `ϑ ≤ k.cf ∧ k.Kf ≤ 16 d₁` (`ϑ ∈ [thetaLo, 1/32]`), `hcn, hcv : c ≤ ϑ/90` and the
budgets of the computed hull at `ϑ`.  The deterministic items (i), (iii) are the theorems of the exponent-generic copies
`DirApproxV3KLAsmExp{Cert, Rounds, Out, Main, Comp}` (namespace `SqrtDiffusion.RhoJ.ExpG`, built on the `ExpG` copies of the hull layers).
The probability layer does not read the exponent; its statements are repeated for the new structure.

* `dirKL_forward_moment_euler`, `dirKL_forward_moment_query`: the supply of the forward-point moments `(ϑ, 16 d₁)` from the starting event
  `(1/32, 16 d₁)` (`SqrtDiffusion.RhoJ.ExpG.expMoment_at_point`: `forwardPreserving_thirtyTwo` and Jensen scaling), at the computed Euler point and at every query
  point within distance `1` of `z + (e^{3h} - 1) m_s(z)`;
* `DirKLStartupMarginsExp`: the three startup margins `ht, hΔ, hεst` at `ϑ`.  The margins `S.startup_margins` of the schedule are at `ϑ = 1/32`;
  at `ϑ < 1/32` the radius `eulerTiltCommonRadius ϑ` and the constants `coarseStartupMeanConstant ϑ`, `1152/ϑ` change.  They follow from the
  constants-only calibration at `ϑ` (`hcal : ExpG.DirectCoarseResidualCalibrationExp ϑ S.c S.X.Cstar`, a field of the structure; `startup_margins_exp`).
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

/-- The lower end of the admissible exponent range (`SqrtDiffusion.RhoJ.ExpG.thetaLo = 10⁻⁶`). -/
abbrev thetaLo : ℝ := SqrtDiffusion.RhoJ.ExpG.thetaLo

/-- **The startup margins at the exponent `ϑ`** (`D = 16 d₁`, `τ₀ = h/2^J`, `ε = ε_h`, `E_c = S.Ec h`), the `ϑ`-version of `S.startup_margins`. -/
def DirKLStartupMarginsExp (S : DirApproxSchedData) (h ϑ : ℝ) : Prop :=
  directCoarseStartup S.J h ≤ eulerTiltCommonRadius ϑ / (16 * S.d1) ∧
  (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤ eulerTiltCommonRadius ϑ / Real.sqrt (16 * S.d1) ∧
  Real.exp (directCoarseStartup S.J h) * S.Ec h +
      SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant ϑ * directCoarseStartup S.J h * (16 * S.d1) * Real.sqrt (16 * S.d1) +
    (1152 / ϑ) * ((Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h) * (16 * S.d1) ≤ S.eps h

/-- **The hypothesis structure of the end-to-end assembly at the exponent `ϑ`** (`docs/implementation/T5-v3-assembly-exp.md`; the structure `DirApproxV3KLAsmInputs` of
`T5-v3-assembly.md`, Section 2, with `hexp_chain` replaced by its `ϑ`-version, `hcn, hcv : c ≤ ϑ/90` and the budgets `hKn, hKv` of the computed hull at the exponent `ϑ`).  Tags in the documentation:
(a) proved by a delivered theorem under further hypotheses, (b) open obstruction. -/
structure DirApproxV3KLAsmExpInputs (S : DirApproxSchedData) (h : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (N : ℕ) (ϑ : ℝ) where
  /-- the exponent of the chain: `thetaLo ≤ ϑ ≤ 1/32` (`SqrtDiffusion.RhoJ.ExpG.thetaLo = 10⁻⁶`) -/
  hϑlo : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ ϑ
  hϑhi : ϑ ≤ 1 / 32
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
  /-- the starting moment `(c_s, K_s) ≥ (ϑ, 16 d₁)` (the starting event `(1/32, 16 d₁)` is the case `ϑ ≤ 1/32`) -/
  hstart_exp : ϑ ≤ k.cs ∧ k.Ks ≤ 16 * S.d1
  /-- **(e) the forward-point moments at the exponent `ϑ`** (replaces `hexp_chain : 1/32 ≤ k.cf ∧ k.Kf ≤ 16 d₁`): the side family
  carries `(c_f, K_f) ≥ (ϑ, 16 d₁)` at the Euler and auxiliary points.  This is what the forward moments supply: from the starting event
  `(1/32, 16 d₁)`, `ForwardMomentsPreserving` gives `(1/131, 40 d₁ + 1218 Δ²)` and Jensen scaling (`PosteriorExpMoment.to_level`) gives `(1/10400, 16 d₁)`
  (`expMoment_at_point`, `dirKL_forward_moment_euler`). -/
  hexp_chain : ϑ ≤ k.cf ∧ k.Kf ≤ 16 * S.d1
  /-- (b) constants of the Picard node stage and validation stage; no `schedNodeConsts` yet -/
  kn : DirKLNodeConsts
  kv : DirKLNodeConsts
  hGn : DirKLNodeGuards (schedParams S h) kn
  hGv : DirKLNodeGuards (schedParams S h) kv
  hknc : kn.cCov = S.X.cCov
  hkvc : kv.cCov = S.X.cCov
  hκn : 0 ≤ kn.κp
  hcn0 : 0 < kn.c
  hcn : kn.c ≤ ϑ / 90
  hκv : 0 ≤ kv.κp
  hcv0 : 0 < kv.c
  hcv : kv.c ≤ ϑ / 90
  hKn : 3 * ((2 * ϑ / 15) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget ϑ (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (N + 1) S.L2)
        (coarseTrajectoryDelta (N + 1) S.L2 h (S.tol h) S.X.Cstar) (S.Ec h)) +
      (S.Ec h + 4 * dirWireDataBound N S.L2 (S.tol h) (S.Ec h) (S.epsN h) * h) ^ 2 ≤ kn.K
  hKv : 3 * ((2 * ϑ / 15) * (1 / 2 * S.Ec h ^ 2) + Real.log 4 +
      SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget ϑ (12 * S.tol h) (16 * S.d1) (coarseTrajectoryQ (N + 1) S.L2)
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
  /-- the constants-only calibration of the startup budgets at the exponent `ϑ` (`ExpG.DirectCoarseResidualCalibrationExp`; a larger lower bound on `C_{L1}`;
  it implies the calibration at `1/32` of the schedule, `toBase`) -/
  hcal : SqrtDiffusion.RhoJ.ExpG.DirectCoarseResidualCalibrationExp ϑ S.c S.X.Cstar
  /-- (a) positivity of the number of probe pairs (derivable from `SchedGuards.momGuards`) -/
  hJc : 0 < (schedParams S h).Jcov
  /-- (b) item (ii) -/
  fail : DirApproxV3KLFailInputs S h prior μ s score k kn kv kl


section Theorems

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **The startup margins at `ϑ` from the calibration** (`A.hcal`): `ExpG` `DirApproxSchedData.startup_margins_exp`. -/
theorem dirKL_startupMarginsExp (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hh : 0 < h) (hhi : h ≤ S.hC) :
    DirKLStartupMarginsExp S h ϑ :=
  S.startup_margins_exp (lt_of_lt_of_le SqrtDiffusion.RhoJ.ExpG.thetaLo_pos A.hϑlo) A.hϑhi A.hcal hh hhi

/-- `0 < N` from `S.J = N + 1` and `2 ≤ J`. -/
theorem dirKL_hN_exp (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) : 0 < N := by
  have h2 : 2 ≤ S.J := S.sched.common.two_le_J
  have := A.hNJ
  omega

/-- **The induction output at the schedule** (`dirKL_rounds_of_good` with the margins of `eq:schedule`): on a history before the first
exception at which every decision is `true`. -/
theorem dirKLAsm_rounds_sched_exp (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ) :
    SqrtDiffusion.RhoJ.ExpG.DirKLRoundsOut ϑ prior (dirKL_hN_exp S prior μ s score A) S.L2 S.d1 h (schedParams S h).L (schedParams S h).Cstar
      S.A.cRho s (S.Ec h) (S.epsN h) (schedParams S h).K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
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
  exact SqrtDiffusion.RhoJ.ExpG.dirKL_rounds_of_good prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h) (schedParams_Nval_pos S h) p
    S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ hρ S.X.κ_le score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl A.hstart_exp
    A.hexp_chain A.hκn A.hcn0 A.hcn q hgood hall hEc hδ hrate' (S.epsN_nonneg h) A.hKn A.hεnB


/-- **Item (i) of `prop:predictor-certificate`, assembled for the executed coarse step under `eq:schedule`** (deterministic, on a history
before the first exception at which every decision is `true`): the output of the induction (`T_0`, `T_j`, nodal errors `≤ ε_n`, data bound), the
cache error, the posterior bounds `‖C_u(Z^P(u))‖_F ≤ 632·12 L_h` and the exponential moment bound along the stored candidate
`Z^P = Z^{[K_Pic]}` at every `u ∈ [s, s+h]` (panels: `dirWire_node_moment`; startup interval: *proved* from the forward moments), and the closeness of
the computed to the exact-score iterates with the Lipschitz bound.  The residual bound `eq:predictor-bounds` is `dirKLAsm_residual_sched_exp`. -/
theorem dirKLAsm_certificates_sched_exp (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ) :
    SqrtDiffusion.RhoJ.ExpG.DirKLRoundsOut ϑ prior (dirKL_hN_exp S prior μ s score A) S.L2 S.d1 h (schedParams S h).L (schedParams S h).Cstar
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
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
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
  obtain ⟨ht, hΔ, -⟩ := dirKL_startupMarginsExp S prior μ s score A hh hhi
  rw [A.hNJ] at ht hΔ
  have := SqrtDiffusion.RhoJ.ExpG.dirKLAsm_certificates prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ hρ S.X.κ_le score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl A.hstart_exp
    A.hexp_chain A.hκn A.hcn0 A.hcn q hgood hall hEc hδ hrate' (S.epsN_nonneg h)
    (S.Ec_le_epsN hB.Kest_ge hhi) A.hKn A.hεnB (S.sched.common.one_lt_d1.le) ht hΔ A.hh2 A.hK1 A.hRs
    A.hKR A.hradius A.hD A.hDq A.hκL
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩


/-- **The first bound of `eq:predictor-bounds` at the schedule** (`dirKLAsm_residual` with the numerics of `eq:schedule`: startup margins,
`hgrid_coarse`, the residual validation constants).  Coarse intervals `h_f < h ≤ h_c`.  Needs `hX : DirApproxCompExtra S.c`.  The validation
estimate errors are derived (no field `val_acc`). -/
theorem dirKLAsm_residual_sched_exp (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hF : S.hF < h) (hhi : h ≤ S.hC)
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
  have hN := dirKL_hN_exp S prior μ s score A
  have hrounds := dirKLAsm_rounds_sched_exp S prior μ s score A hlo hhi q hgood hall
  have hside := dirKLAsm_side_of_good prior hgood hall
  have hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h := (hside .cache).2
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
  obtain ⟨hEc, -, -⟩ := S.margins hlo hhi
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hlocS : PosteriorExpMoment prior s q.1 ϑ (16 * S.d1) :=
    (((hside .startCov).1.1).mono A.hstart_exp.1).mono_budget A.hstart_exp.2
  obtain ⟨ht, hΔ, hεst⟩ := dirKL_startupMarginsExp S prior μ s score A hh hhi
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
  exact (SqrtDiffusion.RhoJ.ExpG.dirKLAsm_residual prior hN (schedParams S h) hJN (schedParams_two_le_J S h) (schedParams_Nval_pos S h) p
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
`dirKL_all_decisions`), then the induction (`dirKLAsm_rounds_sched_exp`), `hLip` (`dirKLAsm_certificates_sched_exp`), the validation accuracy (derived), and the
residual test (`dirKL_residualDecision_of_good`). -/
theorem dirKLAsm_completeness_exp (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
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
  have hrounds := dirKLAsm_rounds_sched_exp S prior μ s score A hlo hhi q hgood hall
  have hcert := dirKLAsm_certificates_sched_exp S prior μ s score hB A hlo hhi q hgood hall
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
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
  have hres := SqrtDiffusion.RhoJ.ExpG.dirKL_residualDecision_of_good prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ rfl score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl
    (S.epsN_nonneg h) A.hNJ q hgood hall hrounds (hcert.2.1.trans (S.Ec_le_epsN hB.Kest_ge hhi)) hcert.2.1 hEc' A.hκv
    A.hcv0 A.hcv A.hKv A.hεv hL0 hcert.2.2.2.2 (by linarith) hh hexact (S.sched.epsilon_pos h) hCL S.A.Cest_ge hest hsum
  rw [dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) (S.prec_pos h)]
  exact ⟨hall, hres⟩


/-- **The localization failure at the starting point has mass at most `e^{-p}`**: with the starting moment `(c_s, K_s) = (1/32, 16 (d_* + p))` of
the side family, the histories violating the starting moment lie over `{z | NominalMomentBad}`, which has `q_s`-mass at most `e^{-p}`
(`nominalMoment_source_bad_measure_le`); `μ ≤ q_s`. -/
theorem dirKL_startLoc_failure_le_exp (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) [IsFiniteMeasure μ]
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

The per-history statements are `dirKLAsm_certificates_sched_exp`, `dirKLAsm_residual_sched_exp` (item (i)) and `dirKLAsm_completeness_exp` (item (iii)), all on histories
before the first exception (`dirKLAsmGood`), whose complement is decomposed by `dirKLAsm_not_good_exc`.  Not bounded: the localization failure at the forward
points, the anchor accuracy failures at the auxiliary, node and validation points, and `RetAllᶜ` (the density-ratio exceptional probability); see the documentation. -/
theorem dirKL_predictorCertificate_coarse_exp [IsFiniteMeasure μ] (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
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
/-! ### Aliases of the generic (any `P.J = N + 1`) theorems at the exponent `ϑ` -/

/-- The induction output `T_k` (`ExpG.DirKLRoundsOut ϑ`) before the first exception, at the exponent `ϑ` (generic form of `dirKLAsm_rounds_sched_exp`). -/
alias dirKL_rounds_of_good_exp := SqrtDiffusion.RhoJ.ExpG.dirKL_rounds_of_good

/-- **Item (i) of `prop:predictor-certificate` at the exponent `ϑ`** (generic form; `dirKLAsm_certificates` with `hexp_chain` replaced by
`ϑ ≤ k.cf ∧ k.Kf ≤ 16 d₁`, `hcn : kn.c ≤ ϑ/90`, the startup margins at `ϑ`). -/
alias dirKLAsm_certificates_exp := SqrtDiffusion.RhoJ.ExpG.dirKLAsm_certificates

/-- **The residual bound of item (i) at the exponent `ϑ`** (generic form; `dirKLAsm_residual`). -/
alias dirKLAsm_residual_exp := SqrtDiffusion.RhoJ.ExpG.dirKLAsm_residual

/-- The validation estimates at the exponent `ϑ`. -/
alias dirKL_val_estimates_exp := SqrtDiffusion.RhoJ.ExpG.dirKL_val_estimates

/-! ### The supply of the forward-point moments `(ϑ, 16 d₁)` -/

section Supply

variable {ι : Type} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The forward moment at a query point from the starting event** (the supplier of `hexp_chain`).  From `PosteriorExpMoment prior s z (1/32) (16 d₁)`,
`s ≤ u ≤ s + 3h`, `e^{3h} ≤ 1 + 1/2048` and the pair displacement `‖x - z - (e^{u-s} - 1) m_s(z)‖ ≤ 1`: the exponent `ϑ ≤ 1/131 · 16 d₁/(40 d₁ + 1218)`
(`≥ 1/10400`) and the level `16 d₁` hold at `(u, x)`.  Proof: `forwardPreserving_thirtyTwo` (exponent `1/131`, level `40 d₁ + 1218 Δ²`) and Jensen scaling
(`PosteriorExpMoment.to_level`), as in `SqrtDiffusion.RhoJ.ExpG.expMoment_at_point`. -/
theorem dirKL_forward_moment_query (s u h : ℝ) (z x : EuclideanSpace ℝ ι) {d1 ϑ : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hu0 : s ≤ u) (huh : u ≤ s + 3 * h)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hΔ : ‖channelPosteriorPairDisplacement prior s u z x‖ ≤ 1)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) :
    PosteriorExpMoment prior u x ϑ (16 * d1) := by
  have h1 := SqrtDiffusion.RhoJ.ExpG.expMoment_at_point prior s (u - s) h z
    (channelPosteriorPairDisplacement prior s u z x) hd1 hstart (by linarith) (by linarith) h3e hΔ hϑ
  have e1 : channelEulerPoint prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x) = x := by
    unfold channelEulerPoint channelPosteriorPairDisplacement
    abel
  rw [e1, show s + (u - s) = u by ring] at h1
  exact h1

/-- **The forward moment at the computed Euler look-ahead point** `z + (e^{3h} - 1) m̂` (the Euler slot `l = last` of the program): the cache error
`E_c` with `(e^{3h} - 1) E_c ≤ 1` gives the pair displacement `≤ 1`. -/
theorem dirKL_forward_moment_euler (s h : ℝ) (z cache : EuclideanSpace ℝ ι) {d1 Ec ϑ : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) (hh : 0 ≤ h)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hsmall : (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) :
    PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ϑ (16 * d1) := by
  refine dirKL_forward_moment_query prior s (s + 3 * h) h z _ hd1 hstart (by linarith) le_rfl h3e ?_ hϑ
  have e : channelPosteriorPairDisplacement prior s (s + 3 * h) z (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) =
      (Real.exp (3 * h) - 1) • (cache - Channel.posteriorMean prior s z) := by
    unfold channelPosteriorPairDisplacement Tests.cachedEulerPoint
    rw [show s + 3 * h - s = 3 * h by ring]
    module
  have hv : 0 ≤ Real.exp (3 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 3 * h)
    linarith
  rw [e, norm_smul, Real.norm_of_nonneg hv]
  exact (mul_le_mul_of_nonneg_left hcache hv).trans hsmall

/-- **The forward moment at a computed auxiliary point** `x_k = z + (e^{3h} - 1) m̂ + (shift)`: with `‖shift‖ ≤ r` and
`(e^{3h} - 1) E_c + r ≤ 1`. -/
theorem dirKL_forward_moment_aux (s h Cstar ρ : ℝ) {J : ℕ} (z cache : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) {d1 Ec r ϑ : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) (hh : 0 ≤ h)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hshift : ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r)
    (hsmall : (Real.exp (3 * h) - 1) * Ec + r ≤ 1)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) :
    PosteriorExpMoment prior (s + 3 * h) (directComputedAuxPoint J h Cstar ρ z cache d k) ϑ (16 * d1) :=
  dirKL_forward_moment_query prior s (s + 3 * h) h z _ hd1 hstart (by linarith) le_rfl h3e
    ((dirCert_aux_displacement_le prior s J h Cstar ρ z cache d k hh Ec r hcache hshift).trans hsmall) hϑ

/-- The exponent `ϑ = 1/10400` is admissible in the supply. -/
theorem dirKL_forward_exponent_le {d1 : ℝ} (hd1 : 1 ≤ d1) :
    (1 / 10400 : ℝ) ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Supply

end SqrtDiffusion.Algorithm.DirectApprox
