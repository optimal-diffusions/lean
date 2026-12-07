import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodSupply

/-!
# The good event of the v3 KL assembly: the round induction on a prefix, at the exponent `ϑ`

`docs/implementation/T5-v3-good-event.md`.  Generic (program-free) statements about `(z, m̂, F, prev)` in the exponent-generic chain
`SqrtDiffusion.RhoJ.ExpG`:

* `dirKLGood_roundsOut`: `ExpG.dirKL_rounds_nodes` with the data bound added, for the first `m` rounds (`DirKLRoundsOut ϑ … m`); it reads the auxiliary
  conclusions, moments and node estimates of the rounds `< m` only;
* `dirKLGood_nodeErr_step`: the nodal errors `≤ ε_n` of round `k` from `T_0, …, T_k`, the errors of the rounds `< k` and the node stage of round `k`
  (the step `hstep` inside `dirKL_rounds_nodes`, which is not exported there);
* `dirKLGood_node_displacement`: the real nodes of `prev k` lie within `4 B h` of the Euler curve `z + (e^{t-s} - 1) m̂`, `B` the data bound;
* `dirKLGood_aux_shift`: the auxiliary shift of the next array is at most `2 C_* e^{c_ρ} J² h B` (`dirProp_round_shift_le`).

These are the deterministic ingredients of the localization and anchor accuracy at the later nominal points.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution

section Generic

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

include p in
/-- **The round induction on a prefix, with the data bound** (`DirKLRoundsOut ϑ … m`).  Hypotheses of `dirKL_rounds_nodes` with `K = m`: only
the auxiliary conclusions and moments and the node stage of the rounds `< m` are read. -/
theorem dirKLGood_roundsOut (P : DirApproxParams) (kn : DirKLNodeConsts) (hκn : 0 ≤ kn.κp)
    (hcn0 : 0 < kn.c) (hcn : kn.c ≤ (ϑ / 90)) (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (κ Ec j0 εn : ℝ) (m : ℕ) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal ≤ j0)
    (hexp_start : PosteriorExpMoment prior s z (ϑ) (16 * d1))
    (hexp_euler : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) (ϑ) (16 * d1))
    (hAuxA : ∀ k < m, ∀ pt : HullIndex (N + 1), Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) ≤ 11 * (κ * L))
    (hexp : ∀ k < m, ∀ pt : HullIndex (N + 1), PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) (ϑ) (16 * d1))
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hrate : j0 + 6 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn) *
          Real.sqrt (11 * (κ * L)) +
        2 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn) * Ec ≤ 4 / b)
    (hεn : 0 ≤ εn)
    (hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * L)) ≤ εn)
    (hnode : ∀ k < m,
      (∀ q j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
        (prev k (dirWireNodeTime hN s h q j')) kn.c kn.K) →
      ∀ q j' : Fin (N + 1),
        ‖F k (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) -
            Channel.posteriorMean prior (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))‖ ≤
          dirKLNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))) :
    DirKLRoundsOut ϑ prior hN b d1 h L Cstar cρ s Ec εn m z mhat F prev := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ0 := p.delta_nonneg
  have key := dirKL_rounds_nodes prior hN p P kn hκn hcn0 hcn hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn m hκ
    hstart hcache hEc hEulerA hKL hexp_start hexp_euler hAuxA hexp hδ hrate hεn hKn hεnB hnode
  refine ⟨key.1, key.2, ?_⟩
  intro kk hk i j
  exact dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2
    (key.1 kk hk.le) hcache (p.computed_tilt_guard hδ0 le_rfl hEc)
    (p.computed_epsilon_sq_guard hδ0 le_rfl hEc)
    (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS kk q ht) (key.2 kk hk) i j

include p in
/-- **The node stage of round `k`** (the step `hstep` of `dirKL_rounds_stagewise`): from `T_j` for `j ≤ k`, the nodal errors of the rounds `< k`, the
cache error and the implication `hnode` (the estimates at the nodes of round `k` satisfy `dirKLNodeBound` once the localization holds at them), the nodal
errors of round `k` are at most `ε_n`. -/
theorem dirKLGood_nodeErr_step (P : DirApproxParams) (kn : DirKLNodeConsts) (hκn : 0 ≤ kn.κp)
    (hcn0 : 0 < kn.c) (hcn : kn.c ≤ (ϑ / 90)) (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (Ec εn : ℝ) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hεn : 0 ≤ εn)
    (hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * L)) ≤ εn) (k : ℕ)
    (hT : ∀ j ≤ k, PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
        (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev j))
        (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar))
    (hest : ∀ j < k, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F j) (prev j) q j' ≤ εn)
    (hnode : (∀ q j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
        (prev k (dirWireNodeTime hN s h q j')) kn.c kn.K) →
      ∀ q j' : Fin (N + 1),
        ‖F k (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) -
            Channel.posteriorMean prior (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))‖ ≤
          dirKLNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))) :
    ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn := by
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hB0 : 0 ≤ dirWireDataBound N b L Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L))
    linarith
  have hδ0 := p.delta_nonneg
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hTk := hT k le_rfl
  have hdataB : ∀ j, k = j + 1 → ∀ q' j' : Fin (N + 1),
      ‖dirResData hN s h mhat (F j) (prev j) q' j'‖ ≤ dirWireDataBound N b L Ec εn := by
    intro j hj q' j'
    have hjk : j ≤ k := by omega
    have hTj := hT j hjk
    exact dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2 hTj hcache
      (p.computed_tilt_guard hδ0 le_rfl hEc) (p.computed_epsilon_sq_guard hδ0 le_rfl hEc)
      (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS j q ht)
      (hest j (by omega)) q' j'
  have hmem : ∀ q j' : Fin (N + 1), dirWireNodeTime hN s h q j' ∈ directCoarsePanel (N + 1) s h q := by
    intro q j'
    have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
      sub_pos.mp (directCoarsePanel_width_pos (N + 1) s p.step_pos q)
    exact lobattoNode_mem (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h q.castSucc)
      (directCoarseEndpoint (N + 1) s h q.succ) hab.le j'
  have hmom : ∀ q j' : Fin (N + 1),
      PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
        (directEulerCurve s z mhat (dirWireNodeTime hN s h q j') +
          hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q (dirWireNodeTime hN s h q j')) kn.c kn.K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (dirWireNodeTime hN s h q j')
        (directEulerCurve s z mhat (dirWireNodeTime hN s h q j') +
          hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q
            (dirWireNodeTime hN s h q j')))) ≤ 632 * (12 * L) := fun q j' =>
    dirWire_node_moment prior p hC hc0 hc1 hTk hcache hEc q (hmem q j')
      (dirWire_hull_displacement_le hN p.step_pos z mhat F prev hB0 k hdataB q (hmem q j')) hcn hKn
  have hprevk : ∀ q j', prev k (dirWireNodeTime hN s h q j') =
      directEulerCurve s z mhat (dirWireNodeTime hN s h q j') +
        hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q (dirWireNodeTime hN s h q j') :=
    fun q j' => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS k q (hmem q j')
  have hloc : ∀ q j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
      (prev k (dirWireNodeTime hN s h q j')) kn.c kn.K := fun q j' => by
    rw [hprevk q j']; exact (hmom q j').1
  intro q j'
  have hn := hnode hloc q j'
  have hb : dirKLNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) ≤ εn := by
    refine dirKL_nodeBound_le prior P kn hκn hcn0.le _ _ ?_ hεnB
    rw [hprevk q j']; exact (hmom q j').2
  exact hn.trans hb

include p in
/-- **The real points of `prev k` are within `4 B h` of the Euler curve**: for `t` in a panel,
`prev k t = z + (e^{t-s} - 1) m̂ + (hull displacement)` and the displacement is at most `4 B h` (the data bound `B` of the rounds `< k`). -/
theorem dirKLGood_node_displacement (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (Bn : ℝ) (hB0 : 0 ≤ Bn) (k : ℕ)
    (hdata : ∀ j, k = j + 1 → ∀ q' j' : Fin (N + 1), ‖dirResData hN s h mhat (F j) (prev j) q' j'‖ ≤ Bn)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q) :
    ∃ Δ' : EuclideanSpace ℝ ι, prev k t = z + (Real.exp (t - s) - 1) • mhat + Δ' ∧ ‖Δ'‖ ≤ 4 * Bn * h := by
  refine ⟨hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q t, ?_,
    dirWire_hull_displacement_le hN p.step_pos z mhat F prev hB0 k hdata q ht⟩
  rw [dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS k q ht]
  rfl

include p in
/-- **The auxiliary shift of the next array** (`dirProp_round_shift_le`): from `T_k`, the cache error and the nodal errors `≤ ε_n` of round `k`,
`‖dirCertAuxShift (dirPropArr (k+1)) pt‖ ≤ 2 C_* e^{c_ρ} J² h (2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n)`. -/
theorem dirKLGood_aux_shift (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (Ec εn : ℝ) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (k : ℕ)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
        (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
        (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar))
    (hest : ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) (pt : HullIndex (N + 1)) :
    ‖dirCertAuxShift (N + 1) h Cstar (rhoJ cρ (N + 1)) (dirPropArr hN s h mhat F prev (k + 1)) pt‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn := by
  have := dirProp_round_shift_le prior hN p hC hc0 hc1 p.delta_nonneg le_rfl hT hcache hEc
    (F := F k) (previous := prev k) (εn := εn)
    (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS k q ht) hest pt
  exact this

end Generic

end SqrtDiffusion.RhoJ.ExpG
