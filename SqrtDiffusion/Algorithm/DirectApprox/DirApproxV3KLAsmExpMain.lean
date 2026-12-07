import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmMain
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpOut
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpRounds
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxV3KLPropNode
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxV3KLPropRounds
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxWireRounds
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResProgram
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# End-to-end assembly (v3, forward KL), item (i): certificates and the residual bound before the first exception

`docs/implementation/T5-v3-assembly.md`, Section 1 (i).

* `dirKL_val_loc`: the localization at the validation points from `T_K` (`dirKL_panel_cert`: the validation nodes lie in the panels);
* `dirKLAsm_certificates`: on a history before the first exception that accepts every slot: the induction output, the cache error, the
  exponential moment bound and `‖C_u(Z^P(u))‖_F ≤ 632·12 L_h` along the stored candidate `Z^P = Z^{[K_Pic]}` at every `u ∈ [s, s+h]`
  (startup interval from the forward moments, `dirKL_startup_cert`), and the closeness of the computed to the exact-score iterates;
* `dirKLAsm_residual`: the residual bound `‖d - m_t(Z^P(t))‖ ≤ ε_h` for every one-sided derivative of the stored candidate (`dirRes_coarse_sound_stored`),
  from the acceptance of the residual test and the validation accuracy `dirKL_val_accuracy` (derived outside the validation flag).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section ValLoc

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The localization at the validation points, derived from `T_K`.**  For `P.J = N + 1` and the output `DirKLRoundsOut` of the induction
with `K = K_Pic`: at every validation node `(i, j)` the exponential moment bound `(c, K_v)` (`c ≤ (ϑ/90)`, `K_v` at least the level of
`dirKL_panel_cert`) holds at the stored candidate. -/
theorem dirKL_val_loc {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec εn : ℝ) (hεn : 0 ≤ εn)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) {c Kv : ℝ} (hcn : c ≤ (ϑ/90))
    (hKv : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ Kv) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    PosteriorExpMoment prior (dirApproxValNode hNv s h i j)
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) c Kv ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (dirApproxValNode hNv s h i j)
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j))) ≤ 632 * (12 * P.L) := by
  have hh : 0 < h := p.step_pos
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  have hnom : dirKLValNominal P hJ hNv s h score z sd i j =
      dirKLPrev P hJ s h score z sd P.K (dirApproxValNode hNv s h i j) := by
    unfold dirKLValNominal dirApproxValPoint
    rw [← dirKL_storedBefore_eval (sd := sd) hh P.K]
  rw [hnom]
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hNv ⊢
  subst hPJ
  have hab : directCoarseEndpoint (N + 1) s h i.castSucc < directCoarseEndpoint (N + 1) s h i.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  have hmem : dirApproxValNode hNv s h i j ∈ directCoarsePanel (N + 1) s h i :=
    lobattoNode_mem (by omega : 2 ≤ Nv + 1) _ _ hab.le j
  exact dirKL_panel_cert prior hN p hC hc0 hc1 Ec εn Kp z cache _ _ rfl (fun kk => rfl) hr hεn hcache hEc hcn hKv
    Kp le_rfl i _ hmem

end ValLoc


section Certificates

/-- **Item (i) of `prop:predictor-certificate`, assembled for the executed coarse step (deterministic part).**  For a history `q`
before the first exception (`dirKLAsmGood`) at which every decision of the program is `true`, with `P.J = N + 1`:

1. the induction output `DirKLRoundsOut` (`T_k` for all `k ≤ K_Pic`, nodal errors `≤ ε_n`, data bounds);
2. the cache error `≤ E_c`;
3. the exponential moment bound `(c_n, K_n)` and `‖C_u(Z^P(u))‖_F ≤ 632·12 L_h` along the stored candidate `Z^P = Z^{[K_Pic]}` at every
   `u ∈ [s, s+h]` (panels: `dirWire_node_moment`; startup interval: *proved* from the forward moments, `dirKL_startup_cert`);
4. `‖Z^{[k]}(u) - Z^{[k],⋆}(u)‖ ≤ (56/3) h ε_n` for every `k ≤ K_Pic` and the Lipschitz bound of `m_u` between them. -/
theorem dirKLAsm_certificates {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1) (hJ : 2 ≤ P.J)
    (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (hκ : P.κmom ≤ 3 / 11)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams)
    (hstart_exp : ϑ ≤ k.cs ∧ k.Ks ≤ 16 * d1) (hexp_chain : ϑ ≤ k.cf ∧ k.Kf ≤ 16 * d1)
    (hκn : 0 ≤ kn.κp) (hcn0 : 0 < kn.c) (hcn : kn.c ≤ (ϑ/90))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h P.L P.Cstar)
    (hrate : kl.k0 P h + 6 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          dirWireDataBound N b P.L Ec εn) * Real.sqrt (11 * (P.κmom * P.L)) +
        2 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) * Ec ≤
      4 / b)
    (hεn : 0 ≤ εn) (hEcn : Ec ≤ εn)
    (hKn : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * P.L)) ≤ εn)
    -- the startup interval (margins of the schedule, `startup_margins`)
    (hd1 : 1 ≤ d1) (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / (16 * d1))
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt (16 * d1))
    -- the guards of `lem:shift` at `D = (56/3) h ε_n`
    {R' : ℝ} (hh2 : h ≤ 1 / 2) (hK1 : 1 ≤ kn.K) (hR : 0 ≤ R') (hKR : kn.K ≤ R' ^ 2)
    (hradius : kn.K + 1 + Real.log (4 / kn.c) ≤ kn.c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius kn.c))
    (hDq : (56 / 3 * h * εn) ^ 2 / kn.c ≤ 1)
    (hκL : 4 * h * (3 * max 1 (632 * (12 * P.L))) ≤ 1 / 4) :
    DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
        (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
        (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)) ∧
      ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec ∧
      (∀ u ∈ Icc s (s + h),
        PosteriorExpMoment prior u (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K u) kn.c kn.K ∧
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
          (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K u))) ≤ 632 * (12 * P.L)) ∧
      (∀ kk ≤ P.K, ∀ u ∈ Icc s (s + h),
        ‖dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
          directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) kk u‖ ≤
          56 / 3 * h * εn) ∧
      (∀ kk ≤ P.K, ∀ u ∈ Icc s (s + h),
        ‖Channel.posteriorMean prior u (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u) -
            Channel.posteriorMean prior u (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
              (Channel.posteriorMean prior) kk u)‖ ≤
          3 * max 1 (632 * (12 * P.L)) *
            ‖dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
              directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) kk u‖) := by
  have hrounds := dirKL_rounds_of_good prior hN P hPJ hJ hNv p hC hc0 hc1 hρ hκ score k kn kv Ec εn kl hstart_exp
    hexp_chain hκn hcn0 hcn q hgood hall hEc hδ hrate hεn hKn hεnB
  have hh : 0 < h := p.step_pos
  have hside := dirKLAsm_side_of_good prior hgood hall
  have hcacheC : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec := (hside .cache).2
  have hlocStart : PosteriorExpMoment prior s q.1 (ϑ) (16 * d1) :=
    ((hside .startCov).1.1.mono hstart_exp.1).mono_budget hstart_exp.2
  refine ⟨hrounds, hcacheC, ?_⟩
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  have hB0 : 0 ≤ dirWireDataBound N b L' Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L'))
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcacheC
    linarith
  have hKn' : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L') (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L' C) Ec) + Ec ^ 2 ≤ kn.K := by
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcacheC
    have : Ec ^ 2 ≤ (Ec + 4 * dirWireDataBound N b L' Ec εn * h) ^ 2 := by
      have : 0 ≤ 4 * dirWireDataBound N b L' Ec εn * h := by positivity
      nlinarith
    linarith
  have hstartup := dirKL_startup_cert_T0 prior hN p hC hc0 hc1 Ec z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) (hrounds.1 0 (Nat.zero_le _)) hcacheC hEc hd1 ht hΔ hcn hKn'
  have hcert := dirKL_cert_all prior hN p hC hc0 hc1 Ec εn Kp z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) hrounds hεn hcacheC hEc hcn hKn (fun kk _ => hstartup kk)
  have hdisp := dirKL_displacement prior hN p hC hc0 hc1 Ec εn hεn hEcn hh2 Kp z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) hrounds hcacheC hEc
    hcn0 hcn hKn (fun kk _ => hstartup kk) hK1 hR hKR hradius hD hDq hκL
  exact ⟨fun u hu => hcert Kp le_rfl u hu, hdisp.1, hdisp.2⟩

end Certificates


section ValEst

/-- **The validation estimates are accurate (derived)**: on `Good` with every decision `true`, the estimates `dirApproxV3GridValues` of the
residual draws are within `ε_est` of the posterior mean at every validation point (`dirKL_val_accuracy`, `dirKL_val_loc`, `dirKL_nodeBound_le`). -/
theorem dirKL_val_estimates {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s εest : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) (hεn : 0 ≤ εn)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hκv : 0 ≤ kv.κp) (hcv0 : 0 < kv.c) (hcv : kv.c ≤ (ϑ/90))
    (hKv : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kv.K)
    (hεv : dirKLNodeBoundAt P kv (632 * (12 * P.L)) ≤ εest) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    ‖dirApproxV3GridValues s (dirApproxV3Cache score s q.1) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K)) score
        (dirApproxV3KLToSeeds q.2).residual i j -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K) i j)‖ ≤ εest := by
  have hvloc := dirKL_val_loc prior hN P hPJ hJ hNv p hC hc0 hc1 score Ec εn hεn q hr hcache hEc hcv hKv
  have h1 := dirKL_val_accuracy prior hgood hall (fun i j => (hvloc i j).1) i j
  exact h1.trans (dirKL_nodeBound_le prior P kv hκv hcv0.le _ _ (hvloc i j).2 hεv)

end ValEst

section Residual

/-- **The first bound of `eq:predictor-bounds` for the stored candidate** (`lem:coarse-residual`, soundness; item (i)): if the executed
residual test accepts (`hres`), then at every panel point `t` every one-sided derivative `d` of the candidate `Z^P = Z^{[K_Pic]}` within
the panel satisfies `‖d - m_t(Z^P(t))‖ ≤ ε_h`.  The validation estimate errors are *derived*: outside the validation flag
(`dirKL_val_accuracy`, localization at the validation points from `T_K`, `dirKL_val_loc`), they are at most `ε_est`, with
`dirKLNodeBoundAt P kv (632·12 L_h) ≤ ε_est` (`hεv`). -/
theorem dirKLAsm_residual {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s CL Cest Cgrid Vb εest D : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hε : 0 < P.ε) (hKpos : 0 < P.K)
    (hκres : P.κres = approxResidualKappa CL P.Nval)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) (hεn : 0 ≤ εn)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hres : dirApproxV3KLResidualDecision P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) = true)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    -- the validation stage
    (hκv : 0 ≤ kv.κp) (hcv0 : 0 < kv.c) (hcv : kv.c ≤ (ϑ/90))
    (hKv : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kv.K)
    (hεv : dirKLNodeBoundAt P kv (632 * (12 * P.L)) ≤ εest)
    -- the startup margins and the grid
    (hD : 1 ≤ D) (hDmom : PosteriorExpMoment prior s q.1 (ϑ) D)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / D)
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt D)
    (hεstart : Real.exp (directCoarseStartup (N + 1) h) * Ec +
      coarseStartupMeanConstant ϑ * directCoarseStartup (N + 1) h * D * Real.sqrt D +
        (1152/ϑ) * ((Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec) * D ≤ P.ε)
    (hVb : Real.exp cρ * ((6 + 2 * Real.log N) * dirWireDataBound N b P.L Ec εn) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * P.L)) +
        2 * Ec ≤ Vb)
    (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * ((N + 1 : ℕ) : ℝ) * Real.log (2 + Cgrid * ((N + 1 : ℕ) : ℝ) * Vb / P.ε) ≤
      (P.Nval : ℝ) + 1)
    (hest : εest ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1))) :
    (∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K) d
        (directCoarsePanel (N + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K t)‖ ≤ P.ε) ∧
    (∀ t ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K) d t →
      ‖d - Channel.posteriorMean prior t (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K t)‖ ≤ P.ε) := by
  have hh : 0 < h := p.step_pos
  have hdata := hr.2.2
  -- the validation accuracy (derived)
  have hvloc := dirKL_val_loc prior hN P hPJ hJ hNv p hC (le_of_lt hcρ) hc1 score Ec εn hεn q hr hcache hEc hcv hKv
  have hmval0 : ∀ i j, ‖dirApproxV3GridValues s (dirApproxV3Cache score s q.1) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K)) score
        (dirApproxV3KLToSeeds q.2).residual i j -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K) i j)‖ ≤ εest := by
    intro i j
    have h1 := dirKL_val_accuracy prior hgood hall (fun i j => (hvloc i j).1) i j
    refine h1.trans (dirKL_nodeBound_le prior P kv hκv hcv0.le _ _ (hvloc i j).2 hεv)
  have hacc' : approxAccepts (approxResidualStatistic
      (dirApproxValDerivative hJ hNv s h (dirApproxV3Cache score s q.1)
        (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K))
      (dirApproxV3GridValues s (dirApproxV3Cache score s q.1) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K)) score
        (dirApproxV3KLToSeeds q.2).residual)) P.κres P.ε = true := hres
  have hCL0 : 0 < CL := by
    have h1 : 0 < CL * Real.log ((P.Nval : ℝ) + 1) := by linarith
    have h2 : 0 < Real.log ((P.Nval : ℝ) + 1) := Real.log_pos (by
      have : (0 : ℝ) < P.Nval := by exact_mod_cast hNv
      linarith)
    exact (pos_iff_pos_of_mul_pos h1).2 h2
  have hres' := (dirApproxResidualAccepts_iff hNv CL P.ε hCL0 hε.le _ _).1 (by rw [← hκres]; exact hacc')
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hKpos hκres hε hCL hgrid hest hmval0 hres' hεv ⊢
  subst hPJ
  obtain ⟨K', rfl⟩ : ∃ K', Kp = K' + 1 := ⟨Kp - 1, by omega⟩
  have hδ0 := p.delta_nonneg
  have hstored : dirApproxV3VStoredBefore _ hJ s h score z sd.toV3 (K' + 1) =
      some (dirResData hN s h cache (dirKLRowField _ hJ s h score z sd K') (dirKLPrev _ hJ s h score z sd K')) := by
    show some (dirApproxV3VRoundData _ hJ s h score z sd.toV3 K') = _
    rw [dirKL_roundData_eq hh K']
    rfl
  have hB : ∀ q' j', ‖dirResData hN s h cache (dirKLRowField _ hJ s h score z sd K') (dirKLPrev _ hJ s h score z sd K')
      q' j'‖ ≤ dirWireDataBound N b L' Ec εn := fun q' j' => hdata K' (Nat.lt_succ_self K') q' j'
  have hTK := hr.1 (K' + 1) le_rfl
  rw [hstored] at hres' hmval0
  have key := dirRes_coarse_sound_stored prior hN hNv p hh hC hcρ hcρ1 hc1 hε hδ0 le_rfl hTK hcache hEc hB hD hDmom ht hΔ
    hεstart hVb hCg hCL hCest hgrid hest _ hmval0 hres'
  have e : coarseStoredEval hJ s h z cache (some (dirResData hN s h cache (dirKLRowField _ hJ s h score z sd K')
      (dirKLPrev _ hJ s h score z sd K'))) = dirKLPrev _ hJ s h score z sd (K' + 1) := rfl
  rw [e] at key
  exact key

end Residual

end SqrtDiffusion.RhoJ.ExpG

