import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodPoints

/-!
# The good event of the v3 KL assembly: the deterministic inclusions at the auxiliary, node and validation slots

`docs/implementation/T5-v3-good-event.md`.  For a history `q` retained at a slot `σ` (reached, every earlier slot has its side conditions and no false
decision) the localization and anchor accuracy of `σ` follow deterministically from the starting event, the cache error and the earlier slots:

* `dirKLGood_nodeErr_of_slots` (namespace `RhoJ.ExpG`): the nodal errors `≤ ε_n` of round `k` from the node slots of round `k`;
* `dirKLGood_aux_inc`: `Retained (auxCov k p) ⊆ dirKLGoodLoc (auxCov k p) ∩ dirKLAsmAnc (auxCov k p)`;
* `dirKLGood_node_anc`: the anchor accuracy at an unshared Picard node;
* `dirKLGood_val_anc`: the anchor accuracy at an unshared validation node.

Numerical hypotheses are collected in `DirKLGoodNum`.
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

/-- **The nodal errors `≤ ε_n` of round `k` from the node slots of round `k`**: if `T_0, …, T_k` hold, the nodal errors of the rounds `< k` are at most `ε_n`,
and every unshared node slot `(k, i, j)` has its side conditions and no false decision, then the nodal errors of round `k` are at most `ε_n`. -/
theorem dirKLGood_nodeErr_of_slots {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (kn kv : DirKLNodeConsts) (k : DirKLConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (kk : Fin P.K)
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hT : ∀ j ≤ kk.val, PositiveTrajectoryTested ϑ prior s q.1 (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h P.Cstar (rhoJ cρ (N + 1)) q.1 (dirApproxV3Cache score s q.1)
        (dirPropArr hN s h (dirApproxV3Cache score s q.1)
          (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
          (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)) j))
      (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar))
    (hest : ∀ j < kk.val, ∀ q' j' : Fin (N + 1), dirWireNodeErr prior hN s h
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) j)
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) j) q' j' ≤ εn)
    (hnodes : ∀ i j : Fin P.J, ¬ (i.val ≠ 0 ∧ j.val = 0) →
      q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl (.node kk i j) ∧
        q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl (.node kk i j)) :
    ∀ q' j' : Fin (N + 1), dirWireNodeErr prior hN s h
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk.val)
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk.val) q' j' ≤ εn := by
  classical
  have hh : 0 < h := C.p.step_pos
  have hPJ := C.hPJ
  have p := C.p
  have hC := C.hC
  have hc0 := C.hc0
  have hc1 := C.hc1
  have hEc := C.hEc
  have hεn := C.hεn
  have hKn := C.hKn
  have hεnB := C.hεnB
  have hκn := C.hκn
  have hcn0 := C.hcn0
  have hcn := C.hcn
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at p hC hEc hKn hεnB hT hest hnodes ⊢
  refine dirKLGood_nodeErr_step prior hN p _ kn hκn hcn0 hcn hC hc0 hc1 z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) Ec εn hcache hEc hεn
    hKn hεnB kk.val hT hest ?_
  intro hloc q' j'
  obtain ⟨ht, hx, he⟩ := dirKL_node_identification (hJ := hJ) (s := s) (score := score) (z := z) (sd := sd) hh kk.val q' j'
  have hns := dirApproxOwner_unshared hJ q' j'
  have hg1 := hnodes (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 hns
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

end SqrtDiffusion.RhoJ.ExpG
