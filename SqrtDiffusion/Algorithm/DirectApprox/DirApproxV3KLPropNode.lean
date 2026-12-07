import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireRounds

/-!
# `main_upper_v3` with the forward KL program: the stagewise induction with the node stage

Retarget of the stagewise and node-stage parts of `DirApproxWireRounds.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.5).
Reused unchanged from v2: `dirWireNodeErr`, `dirWireDataBound`, `dirWireNodeTime`, `dirWire_hull_displacement_le`, `dirWire_node_moment`
(localization and covariance at the real nodes from `T_k`, exponent `≤ 1/2880`).  New:

* `DirKLNodeConsts`, `dirKLNodeBound`: the node estimate of `main_upper_v3` is `covarianceProbeEstimate field u a x (e^{u-s} m̂^cache) g` with one Gaussian
  `g` and a deterministic anchor (`dirApproxV3RowField`), so its accuracy is `Tests.approxMomRetainedProbeA_error_le`:
  `|m̂^est − m_u(x)| ≤ probeOffset + probeSlope·|C_u(x)|_F` outside the likelihood tail event (mass `κ_p^{-p}`) and under the returned-error bound;
* `dirKL_rounds_stagewise`, `dirKL_rounds_nodes`: the round induction in which the node stage is the implication "localization at the nodes of round `k` ⇒ the estimates
  satisfy `dirKLNodeBound`", with the forward KL certificate `hKL` at the Euler point instead of the Jeffreys bound.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution

/-- The absolute constants of one node estimate stage: tail exponent `p`, exponential moment exponent `c` and level `K` at the node,
anchor radius `R`, tail multiplier `κ_p`, and the prescribed returned-estimate error `c_cov √a L`. -/
structure DirKLNodeConsts where
  p : ℝ
  c : ℝ
  K : ℝ
  R : ℝ
  κp : ℝ
  cCov : ℝ

/-- The accuracy of the node estimate at `(u, x)`: `probeOffset + probeSlope·|C_u(x)|_F`. -/
def dirKLNodeBound {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (kn : DirKLNodeConsts) (u : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Tests.approxMomProbeOffset P.a kn.p kn.c kn.R kn.cCov P.L kn.κp +
    Tests.approxMomProbeSlope P.a kn.p kn.c kn.κp * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))

/-- The node bound where the covariance is at most `Lcov`. -/
def dirKLNodeBoundAt (P : DirApproxParams) (kn : DirKLNodeConsts) (Lcov : ℝ) : ℝ :=
  Tests.approxMomProbeOffset P.a kn.p kn.c kn.R kn.cCov P.L kn.κp +
    Tests.approxMomProbeSlope P.a kn.p kn.c kn.κp * Lcov

/-- **The node bound is at most `ε_n` where the covariance is at most `Lcov`.** -/
theorem dirKL_nodeBound_le {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (P : DirApproxParams) (kn : DirKLNodeConsts) (hκ : 0 ≤ kn.κp)
    (hc : 0 ≤ kn.c) (u : ℝ) (x : EuclideanSpace ℝ ι) {Lcov εn : ℝ}
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ Lcov)
    (hεn : dirKLNodeBoundAt P kn Lcov ≤ εn) :
    dirKLNodeBound prior P kn u x ≤ εn := by
  refine le_trans ?_ hεn
  unfold dirKLNodeBound dirKLNodeBoundAt
  have := Tests.approxMomProbeSlope_nonneg P.a kn.p kn.c kn.κp hc hκ
  have := mul_le_mul_of_nonneg_left hcov this
  linarith

section Stagewise

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

include p in
/-- **Stagewise round induction.**  Suppose the hypotheses of `dirKL_rounds_tested_of_scale` except the nodal
estimate errors, and suppose that the nodal estimate errors of round `k` follow from `T_0, …, T_k` and the
errors of the rounds `< k` (`hstep`).  Then `T_k` holds for every `k ≤ K` and every round `k < K` has nodal
errors at most `ε_n`. -/
theorem dirKL_rounds_stagewise (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (κ Ec j0 εn : ℝ) (K : ℕ) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal ≤ j0)
    (hexp_start : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hexp_euler : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) (1 / 32) (16 * d1))
    (hAuxA : ∀ k < K, ∀ pt : HullIndex (N + 1), Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) ≤ 11 * (κ * L))
    (hexp : ∀ k < K, ∀ pt : HullIndex (N + 1), PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) (1 / 32) (16 * d1))
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn) ≤ coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hrate : j0 + 6 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn)) * Real.sqrt (11 * (κ * L)) +
        2 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
            2 * Ec + εn)) * Ec ≤ 4 / b)
    (hεn : 0 ≤ εn)
    (hstep : ∀ k < K, (∀ j ≤ k, PositiveTrajectoryTested prior s z (hullTestedTime s h)
        (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev j))
        (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) →
      (∀ j < k, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F j) (prev j) q j' ≤ εn) →
      ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) :
    (∀ k ≤ K, PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) := by
  have key : ∀ k, k ≤ K →
      (∀ j < k, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F j) (prev j) q j' ≤ εn) ∧
      (∀ j ≤ k, PositiveTrajectoryTested prior s z (hullTestedTime s h)
        (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev j))
        (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      exact dirKL_rounds_tested_of_scale prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn 0 hκ
        hstart hcache hEc hEulerA hKL hexp_start hexp_euler (fun k hk => absurd hk (Nat.not_lt_zero _))
        (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun k hk => absurd hk (Nat.not_lt_zero _)) hδ hrate hεn
    | succ k ih =>
      intro hk
      obtain ⟨hest_k, hT_k⟩ := ih (Nat.le_of_succ_le hk)
      have hkK : k < K := Nat.lt_of_succ_le hk
      have hnew := hstep k hkK hT_k hest_k
      have hest' : ∀ j < k + 1, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F j) (prev j) q j' ≤ εn := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hest_k j hj'
        · exact hnew
      refine ⟨hest', ?_⟩
      exact dirKL_rounds_tested_of_scale prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn (k + 1)
        hκ hstart hcache hEc hEulerA hKL hexp_start hexp_euler
        (fun j hj => hAuxA j (lt_of_lt_of_le hj hk)) (fun j hj => hexp j (lt_of_lt_of_le hj hk))
        (fun j hj q j' => hest' j hj q j') hδ hrate hεn
  refine ⟨fun k hk => (key k hk).2 k le_rfl, fun k hk => ?_⟩
  exact (key K le_rfl).1 k hk

end Stagewise

section NodeStage

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

include p in
/-- **The round induction with the node stage** (deterministic).  The hypotheses are those of
`dirProp_rounds_tested_of_scale` except the nodal estimate errors, which are replaced by the node stage
`hnode`: *if the exponential moment bound `PosteriorExpMoment … c K` holds at the nodes `prev k (u_{ij})` of
round `k`, then the estimates of round `k` at these nodes satisfy `dirKLNodeBound`* (the conclusion of
`Tests.approxMomRetainedProbeA_error_le`, supplied by the node flags of `DirApproxV3KLPropNodeSlot.lean`).  The
localization at the nodes and the covariance at them are derived from `T_k` and the data bound of round `k - 1`
(`dirWire_node_moment`, `dirWire_hull_displacement_le`).  Conclusion: `T_k` for all `k ≤ K` and the nodal errors
`≤ ε_n` of every round `k < K`. -/
theorem dirKL_rounds_nodes (P : DirApproxParams) (kn : DirKLNodeConsts) (hκn : 0 ≤ kn.κp)
    (hcn0 : 0 < kn.c) (hcn : kn.c ≤ 1 / 2880) (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (κ Ec j0 εn : ℝ) (K : ℕ) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal ≤ j0)
    (hexp_start : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hexp_euler : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) (1 / 32) (16 * d1))
    (hAuxA : ∀ k < K, ∀ pt : HullIndex (N + 1), Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) ≤ 11 * (κ * L))
    (hexp : ∀ k < K, ∀ pt : HullIndex (N + 1), PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev (k + 1))
        pt) (1 / 32) (16 * d1))
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h L Cstar)
    (hrate : j0 + 6 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn) *
          Real.sqrt (11 * (κ * L)) +
        2 * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b L Ec εn) * Ec ≤ 4 / b)
    (hεn : 0 ≤ εn)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * L)) ≤ εn)
    (hnode : ∀ k < K,
      (∀ q j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
        (prev k (dirWireNodeTime hN s h q j')) kn.c kn.K) →
      ∀ q j' : Fin (N + 1),
        ‖F k (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) -
            Channel.posteriorMean prior (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))‖ ≤
          dirKLNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))) :
    (∀ k ≤ K, PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar)) ∧
    (∀ k < K, ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F k) (prev k) q j' ≤ εn) := by
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hB0 : 0 ≤ dirWireDataBound N b L Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L))
    linarith
  have hδ0 := p.delta_nonneg
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ' : (Real.exp (3 * h) - 1) * Ec +
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
          2 * Ec + εn) ≤ coarseTrajectoryDelta (N + 1) b h L Cstar := hδ
  refine dirKL_rounds_stagewise prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn K hκ hstart
    hcache hEc hEulerA hKL hexp_start hexp_euler hAuxA hexp hδ' hrate hεn ?_
  intro k hk hT hest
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
  have hn := hnode k hk hloc q j'
  have hb : dirKLNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) ≤ εn := by
    refine dirKL_nodeBound_le prior P kn hκn hcn0.le _ _ ?_ hεnB
    rw [hprevk q j']; exact (hmom q j').2
  exact hn.trans hb

end NodeStage

end SqrtDiffusion.Algorithm.DirectApprox
