import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpCert
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpCert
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
# End-to-end assembly (v3, forward KL), item (i): the induction output from `Good` (defects (d), (e))

`dirKL_rounds_of_good`: on a history before the first exception (`dirKLAsmGood`) at which every decision of the program is `true`, the output
`DirKLRoundsOut` of the ordered induction holds.  Compared with `dirAsm_rounds_of_good` (v2):

* the node premise `hnode` of `dirKL_rounds_nodes` is derived from `Good` (defect D3 of the KL chain review): the anchor accuracy and the
  returned-error bound of the node slot are side conditions, the localization at the nodes is derived from `T_k`
  (`dirWire_node_moment`), and the false decision at the node excludes the failure of `dirKLNodeBound`; shared endpoints go through the owner slot;
* the forward KL certificate `hKL` is the conclusion of the last Euler slot (the KL part of `dirKLAsmBad (eulerCov last)`);
* the moment exponent (defect (e)): the starting moment `(c_s, K_s)` and the forward-point moments `(c_f, K_f)` of the side conditions are weakened
  to `(ϑ, 16 d_1)` by the explicit hypotheses `hstart_exp`, `hexp_chain` (`PositiveTrajectoryTestedExp.toTested` for the chain at exponent `ϑ`).
  The exponent hypothesis `hexp_chain : ϑ ≤ k.cf ∧ k.Kf ≤ 16 d₁` has pointwise suppliers `dirKL_forward_moment_{query,euler,aux}` (exponent `1/10400`, level `16 d₁`, from the starting event, the cache error and the displacement bound); see `docs/implementation/T5-v3-assembly-exp.md`.  The forward-slot `Loc` events themselves remain side conditions of the good event.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Conclusions

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

end Conclusions

section Euler

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prior : Measure (EuclideanSpace ℝ ι))
  [IsProbabilityMeasure prior] (Ec : ℝ)

end Euler


section Induction

/-- **The ordered induction on a history before the first exception** (items (d) and (e) of the task).  Let `q = (z, f)` be a history
before the first exception (`dirKLAsmGood`) at which every decision of the program is `true`.  For `P.J = N + 1`, `P.ρ = ρ_J`, the scale
`p`, the starting moment `(c_s, K_s) ≥ (ϑ, 16 d_1)`, the forward-point moments `(c_f, K_f)` with `hexp_chain` and the numerical margins:
`T_k` for every `k ≤ K_Pic`, the nodal estimate errors `≤ ε_n` of every round, and the nodal data bounds. -/
theorem dirKL_rounds_of_good {ι : Type u} [Fintype ι]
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
    (hεn : 0 ≤ εn)
    (hKn : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * P.L)) ≤ εn) :
    DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  classical
  have hh : 0 < h := p.step_pos
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  have hside := dirKLAsm_side_of_good prior hgood hall
  have hconc := fun σ hn hv => dirKLAsm_conclusion_of_good prior hgood hall σ hn hv
  have hcacheC : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec := (hside .cache).2
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) :=
    hconc .startCov (by nofun) (by nofun)
  have hEulerC := dirKL_conclusion_eulerLast P hJ s h score prior Ec hh.le z sd
    (hconc (.eulerCov (Fin.last P.J)) (by nofun) (by nofun))
  have hKLC : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ kl.k0 P h := dirKLAsm_KL_of_good prior hgood hall
  have hAuxC : ∀ kk : Fin P.K, ∀ pt : HullIndex P.J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
        (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk.val pt) ≤ 11 * (P.κmom * P.L) := fun kk pt =>
    hconc (.auxCov kk pt) (by nofun) (by nofun)
  -- localization
  have hlocStart : PosteriorExpMoment prior s z (ϑ) (16 * d1) :=
    ((hside .startCov).1.1.mono hstart_exp.1).mono_budget hstart_exp.2
  have hlocEuler : PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      (ϑ) (16 * d1) :=
    ((dirKL_loc_eulerLast P s h score prior hh.le z k.cf k.Kf (hside (.eulerCov (Fin.last P.J))).1.1.1).mono
      hexp_chain.1).mono_budget hexp_chain.2
  have hlocAux : ∀ kk : Fin P.K, ∀ pt : HullIndex P.J,
      PosteriorExpMoment prior (s + 3 * h) (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk.val pt) (ϑ)
        (16 * d1) := fun kk pt =>
    (((hside (.auxCov kk pt)).1.1).mono hexp_chain.1).mono_budget hexp_chain.2
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at hρ
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ0 := p.delta_nonneg
  have hcoef : ∀ kk, coarseCoefficient hJ (dirApproxV3VRoundData _ hJ s h score z sd.toV3 kk) =
      dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1) := by
    intro kk; funext i r
    rw [dirWire_coarseCoefficient_eq, dirKL_roundData_eq hh kk]; rfl
  have hpt : ∀ kk pt, dirApproxV3VAuxPoint _ hJ s h score z sd.toV3 kk pt =
      directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1))
        pt := by
    intro kk pt
    unfold dirApproxV3VAuxPoint
    rw [SqrtDiffusion.Algorithm.DirectApprox.dirApproxAuxQueryPoint_eq_directComputed, hcoef kk]
    exact congrArg (fun r => directComputedAuxPoint (N + 1) h C r z cache _ pt) hρ
  have key := dirKL_rounds_nodes prior hN p _ kn hκn hcn0 hcn hC hc0 hc1 z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) _ Ec (kl.k0 _ h) εn Kp hκ
    hstartC hcacheC hEc hEulerC hKLC hlocStart hlocEuler ?hAuxA ?hexp hδ hrate hεn hKn hεnB ?hnode
  case hAuxA =>
    intro kk hk pt
    have := hAuxC ⟨kk, hk⟩ pt
    rw [hpt kk pt] at this
    exact this
  case hexp =>
    intro kk hk pt
    have := hlocAux ⟨kk, hk⟩ pt
    rw [hpt kk pt] at this
    exact this
  case hnode =>
    intro kk hk hloc q' j'
    obtain ⟨ht, hx, he⟩ := dirKL_node_identification (hJ := hJ) (z := z) (sd := sd) hh kk q' j'
    have hr' := dirKL_slot_reach_of_all hall (.node ⟨kk, hk⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
    have hg := hgood _ hr'
    have hns := dirApproxOwner_unshared hJ q' j'
    obtain ⟨⟨-, hanc⟩, hscoreN⟩ := hg.1
    have hl : PosteriorExpMoment prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) kn.c kn.K := by
      rw [ht, hx]; exact hloc q' j'
    have hc : q ∈ dirKLNodeConclSet prior _ hJ s h score kn ⟨kk, hk⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 := by
      by_contra hc
      exact hg.2 ⟨⟨hns, hl⟩, hc⟩
    have hdraw : q.2 (.node ⟨kk, hk⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) =
        sd.rounds kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 :=
      (dirKL_toSeeds_rounds_node q.2 ⟨kk, hk⟩ _ _).symm
    change ‖dirKLNodeEst _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2
        (q.2 (.node ⟨kk, hk⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)) -
        Channel.posteriorMean prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
          (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)‖ ≤
      dirKLNodeBound prior _ kn (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) at hc
    rw [hdraw] at hc
    rw [ht, hx, ← he] at hc
    exact hc
  refine ⟨key.1, key.2, ?_⟩
  intro kk hk i j
  have hB0 : 0 ≤ dirWireDataBound N b L' Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L'))
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcacheC
    linarith
  exact dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2
    (key.1 kk hk.le) hcacheC (p.computed_tilt_guard hδ0 le_rfl hEc)
    (p.computed_epsilon_sq_guard hδ0 le_rfl hEc)
    (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z cache (dirKLRowField _ hJ s h score z sd)
      (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) kk q ht) (key.2 kk hk) i j

end Induction

end SqrtDiffusion.RhoJ.ExpG

