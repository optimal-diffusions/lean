import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransferDisp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodPrefix
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpMain

/-!
# Displacement of the computed auxiliary points from the accepted tests of the earlier slots (exponent `ϑ`)

`docs/implementation/T5-v3-comp-transfer.md`, section 4.  `dirKL_auxDisp_of_prefix`: for the auxiliary slot `(k, p)` of the v3 program, on a history before the first
exception that accepts every slot before `auxCov k p`, the computed auxiliary point is within `(6 + 10 C_* e^{c_ρ} J²) h ε_n` of the exact-score one.
This is the hypothesis `hdisp` of `DirKLExactComp`.  It uses the prefix form of the induction (`dirKLGood_rounds_prefix`, rounds `< k`), the node stage of round `k`
(`dirKLGood_nodeErr_step`, from the accepted node slots of round `k`, which precede the auxiliary slots of round `k`), the certificates along the iterates
(`dirKL_startup_cert_T0`, `dirKL_cert_all`) and `dirKL_auxPoint_displacement`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Disp

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Displacement of the computed auxiliary point `(k, p)` from the accepted slots before it** (exponent `ϑ`; hypotheses as in `dirKLAsm_certificates`). -/
theorem dirKL_auxDisp_of_prefix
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
    (hd1 : 1 ≤ d1) (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / (16 * d1))
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt (16 * d1))
    {R' : ℝ} (hh6 : h ≤ 1 / 6) (hK1 : 1 ≤ kn.K) (hR : 0 ≤ R') (hKR : kn.K ≤ R' ^ 2)
    (hradius : kn.K + 1 + Real.log (4 / kn.c) ≤ kn.c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius kn.c))
    (hDq : (56 / 3 * h * εn) ^ 2 / kn.c ≤ 1)
    (hκL : 4 * h * (3 * max 1 (632 * (12 * P.L))) ≤ 1 / 4)
    (kk : Fin P.K) (pp : HullIndex P.J)
    (hbef : ∀ τ < (.auxCov kk pp : DirApproxV3KLSlot P), q ∈ dirApproxV3KLDecisionSet P hJ s h score τ) :
    ‖dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pp -
        directComputedAuxPoint P.J h P.Cstar (rhoJ cρ P.J) q.1 (Channel.posteriorMean prior s q.1)
          (coarseCoefficient hJ
            (directCoarseSamples hJ s h (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior)
              (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
                (Channel.posteriorMean prior) kk))) pp‖ ≤
      (6 + 10 * P.Cstar * Real.exp cρ * (P.J : ℝ) ^ 2) * h * εn := by
  have hh : 0 < h := p.step_pos
  have hreach : ∀ τ, DirKLPre P kk.val τ →
      q ∈ dirApproxV3KLReach P hJ s h score τ := fun τ hτ τ' hτ' =>
    hbef τ' (lt_trans hτ' (dirKLPre_lt_aux τ hτ kk rfl pp))
  have hpre : ∀ τ, DirKLPre P kk.val τ → q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl τ ∧
      q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl τ := fun τ hτ => hgood τ (hreach τ hτ)
  have hdec : ∀ τ, DirKLPre P kk.val τ → q ∈ dirApproxV3KLDecisionSet P hJ s h score τ :=
    fun τ hτ => hbef τ (dirKLPre_lt_aux τ hτ kk rfl pp)
  have hcacheC : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec :=
    ((hpre .cache trivial).1).2
  have hrounds := dirKLGood_rounds_prefix prior hN P hPJ hJ hNv p hC hc0 hc1 hρ hκ score k kn kv Ec εn kl hstart_exp
    hexp_chain hκn hcn0 hcn kk.val kk.2.le q hpre hdec hEc hδ hrate hεn hKn hεnB
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  have hgn : ∀ a b : Fin P.J, q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl (.node kk a b) ∧
      q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl (.node kk a b) := fun a b =>
    hgood _ (fun τ' hτ' => hbef τ' (lt_trans hτ' (dirKLGood_node_lt_aux kk a b pp)))
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  have hnode : (∀ q' j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q' j')
        (dirKLPrev _ hJ s h score z sd kk.val (dirWireNodeTime hN s h q' j')) kn.c kn.K) →
      ∀ q' j' : Fin (N + 1),
        ‖dirKLRowField _ hJ s h score z sd kk.val (dirWireNodeTime hN s h q' j')
            (dirKLPrev _ hJ s h score z sd kk.val (dirWireNodeTime hN s h q' j')) -
          Channel.posteriorMean prior (dirWireNodeTime hN s h q' j')
            (dirKLPrev _ hJ s h score z sd kk.val (dirWireNodeTime hN s h q' j'))‖ ≤
          dirKLNodeBound prior (DirApproxParams.mk (N + 1) Jc Kp Nv a C ρ0 L' κm ℓ κx ε κr) kn
            (dirWireNodeTime hN s h q' j')
            (dirKLPrev _ hJ s h score z sd kk.val (dirWireNodeTime hN s h q' j')) := by
    intro hloc q' j'
    obtain ⟨ht, hx, he⟩ := dirKL_node_identification (hJ := hJ) (z := z) (sd := sd) hh kk.val q' j'
    have hg1 := hgn (dirApproxOwner q' j').1 (dirApproxOwner q' j').2
    have hns := dirApproxOwner_unshared hJ q' j'
    obtain ⟨⟨-, hanc⟩, hscoreN⟩ := hg1.1
    have hl : PosteriorExpMoment prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk.val (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) kn.c kn.K := by
      rw [ht, hx]; exact hloc q' j'
    have hc : q ∈ dirKLNodeConclSet prior _ hJ s h score kn kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 := by
      by_contra hc
      exact hg1.2 ⟨⟨hns, hl⟩, hc⟩
    have hdraw : q.2 (.node kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) =
        sd.rounds kk.val (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 :=
      (dirKL_toSeeds_rounds_node q.2 kk _ _).symm
    change ‖dirKLNodeEst _ hJ s h score z sd kk.val (dirApproxOwner q' j').1 (dirApproxOwner q' j').2
        (q.2 (.node kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)) -
        Channel.posteriorMean prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
          (dirKLNodeNominal _ hJ s h score z sd kk.val (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)‖ ≤
      dirKLNodeBound prior _ kn (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk.val (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) at hc
    rw [hdraw] at hc
    rw [ht, hx, ← he] at hc
    exact hc
  have hnodeK := dirKLGood_nodeErr_step prior hN p _ kn hκn hcn0 hcn hC hc0 hc1 z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun k => rfl) Ec εn hcacheC hEc hεn hKn
    hεnB kk.val hrounds.1 hrounds.2.1 hnode
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcacheC
  have hKn' : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L') (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L' C) Ec) + Ec ^ 2 ≤ kn.K := by
    have hB0 : 0 ≤ dirWireDataBound N b L' Ec εn := by
      unfold dirWireDataBound
      have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L'))
      linarith
    have : Ec ^ 2 ≤ (Ec + 4 * dirWireDataBound N b L' Ec εn * h) ^ 2 := by
      have : 0 ≤ 4 * dirWireDataBound N b L' Ec εn * h := by positivity
      nlinarith
    linarith
  have hstartup := dirKL_startup_cert_T0 prior hN p hC hc0 hc1 Ec z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) (hrounds.1 0 (Nat.zero_le _)) hcacheC hEc hd1 ht hΔ hcn hKn'
  have hcert := dirKL_cert_all prior hN p hC hc0 hc1 Ec εn kk.val z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) hrounds hεn hcacheC hEc hcn hKn (fun k _ => hstartup k)
  have hres := dirKL_auxPoint_displacement prior hN _ rfl hJ hh hρ (by linarith) hc0 score z sd
    (ε := εn) (c := kn.c) (K := kn.K) (R := R') hεn hh6 (hcacheC.trans hEcn) (kk.val + 1)
    (fun k hk i j => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact hrounds.2.1 k hk' i j
      · exact hnodeK i j)
    (fun k hk u hu => hcert k (by omega) u hu) hcn0 hK1 hR hKR hradius hD hDq hκL kk.val (by omega) pp
  exact hres

end Disp

end SqrtDiffusion.RhoJ.ExpG
