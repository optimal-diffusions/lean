import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxLogFree
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode

/-!
# Direct route, wiring (gap A): the round induction with the node stage interleaved

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, the induction over the Picard rounds.

`dirProp_rounds_tested_of_scale` takes the nodal estimate errors of *all* rounds `k < K` as one hypothesis.  The
estimates of round `k` can only be controlled after `T_k` (the tests at the auxiliary points of `arr k`) because
the covariance at the nodes `Z^{[k]}(u_{ij})` and the localization there come from the hull of `arr k`
(`directComputed_real_covariance_le`, `directComputed_real_exp_moment_of_scale`).  This module resolves the
order: round by round, with `K := 0, 1, 2, …` in `dirProp_rounds_tested_of_scale`.

* `dirWire_rounds_stagewise`: if the node errors of round `k` follow from `T_0, …, T_k` and the node errors of
  rounds `< k`, then `T_k` for all `k ≤ K` and the node errors of all rounds `< K`.
* `dirWire_hull_displacement_le`: the real hull displacement of `arr (k+1)` is at most `4 B h`, `B` the data bound
  of round `k` (`dirApproxCoarse_opBound_logfree`).
* `dirWire_node_loc`: the localization `PosteriorExpMoment prior u x c K` at the real node points `prev k (u_{ij})`
  from `T_k` (`directComputed_real_exp_moment_of_scale`), at the exponent `c ≤ 1/2880`.
* `dirWire_nodeBound_le`: the `x`-dependent node bound `dirWireNodeBound` is at most `ε_n` where the covariance is
  at most `632 · 12 L` (`directComputed_real_covariance_le`).
* `dirWire_rounds_nodes`: the rounds induction in which the node stage is the abstract implication
  "localization at the nodes of round `k` ⇒ node estimates satisfy `dirWireNodeBound`" (what the node flags give).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution

section Stagewise

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

/-- The estimate error of the field `F` at the node `j` of the panel `q`, along the iterate `previous`. -/
def dirWireNodeErr (s h : ℝ) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (previous : ℝ → EuclideanSpace ℝ ι) (q j : Fin (N + 1)) : ℝ :=
  ‖F (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
      (directCoarseEndpoint (N + 1) s h q.succ) j)
      (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)) -
    Channel.posteriorMean prior
      (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
      (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j))‖

include p in
/-- **Stagewise round induction.**  Suppose the hypotheses of `dirProp_rounds_tested_of_scale` except the nodal
estimate errors, and suppose that the nodal estimate errors of round `k` follow from `T_0, …, T_k` and the
errors of the rounds `< k` (`hstep`).  Then `T_k` holds for every `k ≤ K` and every round `k < K` has nodal
errors at most `ε_n`. -/
theorem dirWire_rounds_stagewise (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (κ Ec j0 εn : ℝ) (K : ℕ) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hmixed : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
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
      exact dirProp_rounds_tested_of_scale prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn 0 hκ
        hstart hcache hEc hEulerA hmixed hexp_start hexp_euler (fun k hk => absurd hk (Nat.not_lt_zero _))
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
      exact dirProp_rounds_tested_of_scale prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn (k + 1)
        hκ hstart hcache hEc hEulerA hmixed hexp_start hexp_euler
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

/-- The bound `B = 2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n` of the centered nodal data of a round
(`dirRes_data_bound_of_previous`). -/
def dirWireDataBound (N : ℕ) (b L Ec εn : ℝ) : ℝ :=
  2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) + 2 * Ec + εn

/-- The time of the node `j` of the panel `q`. -/
def dirWireNodeTime (s h : ℝ) (q j : Fin (N + 1)) : ℝ :=
  lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
    (directCoarseEndpoint (N + 1) s h q.succ) j

omit hN in
theorem dirWire_hull_displacement_le (hN : 0 < N) (hh : 0 < h) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    {Bn : ℝ} (hB0 : 0 ≤ Bn) (k : ℕ)
    (hdata : ∀ j, k = j + 1 → ∀ q' j' : Fin (N + 1), ‖dirResData hN s h mhat (F j) (prev j) q' j'‖ ≤ Bn)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q) :
    ‖hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q t‖ ≤ 4 * Bn * h := by
  cases k with
  | zero =>
    have : hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev 0) q t =
        (0 : EuclideanSpace ℝ ι) := by simp [hullRealDisplacement, dirPropArr]
    rw [this, norm_zero]
    have := hh.le
    positivity
  | succ j =>
    have hJ : 2 ≤ N + 1 := by omega
    have h1 : t ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := mem_iUnion.mpr ⟨q, ht⟩
    rw [iUnion_directCoarsePanel hJ s hh] at h1
    have hst := directCoarseStartup_pos (N + 1) hh
    have htI : t ∈ Icc s (s + h) := ⟨by linarith [h1.1], h1.2⟩
    have hupd := dirRes_update_eq_euler_add_hull hN s h mhat z hh (F j) (prev j) q ht
    have hdef : directCoarseUpdate hJ s h z mhat (F j) (prev j) t =
        directEulerCurve s z mhat t + directCoarseNodalIntegral hJ s h
          (dirResData hN s h mhat (F j) (prev j)) t := rfl
    have hhull : hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev (j + 1)) q t =
        directCoarseNodalIntegral hJ s h (dirResData hN s h mhat (F j) (prev j)) t := by
      have := hupd.symm.trans hdef
      exact add_left_cancel this
    rw [hhull]
    exact dirApproxCoarse_opBound_logfree hN hJ s hh _ Bn hB0 (hdata j rfl) t htI

include p in
/-- **Localization and covariance at the real points of the iterate `prev k`, from `T_k`.**  If `prev k` is the
Euler curve plus the hull displacement of the array `d`, the tests at the auxiliary points of `d` certify `T_k`,
and the hull displacement at the node is at most `δh`, then at the node time `t` the exponential moment bound
holds with exponent `c ≤ 1/2880` and level `K ≥ 3(…) + (E_c + δh)²`, and the covariance is at most
`632 · 12 L`. -/
theorem dirWire_node_moment {δh : ℝ} (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z mhat : EuclideanSpace ℝ ι}
    {d : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat d) (12 * L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar))
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q)
    (hdisp : ‖hullRealDisplacement (N + 1) s h d q t‖ ≤ δh) {c K : ℝ} (hcn : c ≤ 1 / 2880)
    (hK : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) + (Ec + δh) ^ 2 ≤ K) :
    PosteriorExpMoment prior t (directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d q t) c K ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d q t))) ≤ 632 * (12 * L) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ0 := p.delta_nonneg
  refine ⟨?_, ?_⟩
  · have h1 := directComputed_real_exp_moment_of_scale p (by omega : N + 1 ≠ 0) hC hr.1 hr.2 q ht hδ0 le_rfl
      hT hmhat hEc hdisp
    exact (h1.mono hcn).mono_budget hK
  · exact directComputed_real_covariance_le (by omega : N + 1 ≠ 0) p.step_pos
      p.computed_three_h_le_log_two hC hr.1 hr.2 q ht hT hmhat (p.computed_tilt_guard hδ0 le_rfl hEc)

omit p in
/-- **The node bound is at most `ε_n` where the covariance is at most `Lcov`.** -/
theorem dirWire_nodeBound_le (P : DirApproxParams) (kn : DirWireNodeConsts) (hκ : 0 ≤ kn.κ)
    (hc : 0 < kn.c) (u : ℝ) (x : EuclideanSpace ℝ ι) {Lcov εn : ℝ}
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ Lcov)
    (hεn : kn.κ * (32 * (1 + 1 / kn.c) * Real.sqrt (P.a * kn.p) *
      (Lcov + Real.exp (-kn.c * kn.R ^ 2 / 8))) + (Oracle.queryScale P.a)⁻¹ * kn.δ1 ≤ εn) :
    dirWireNodeBound prior P kn u x ≤ εn := by
  unfold dirWireNodeBound Oracle.likelihoodErrorScale
  refine le_trans ?_ hεn
  have hA : 0 ≤ 32 * (1 + 1 / kn.c) * Real.sqrt (P.a * kn.p) := by positivity
  gcongr

include p in
/-- **The round induction with the node stage** (deterministic).  The hypotheses are those of
`dirProp_rounds_tested_of_scale` except the nodal estimate errors, which are replaced by the node stage
`hnode`: *if the exponential moment bound `PosteriorExpMoment … c K` holds at the nodes `prev k (u_{ij})` of
round `k`, then the estimates of round `k` at these nodes satisfy `dirWireNodeBound`* (the conclusion of
`Oracle.coarse_prescribed_estimate_accuracy`, supplied by the node flags of `DirApproxWireUnion.lean`).  The
localization at the nodes and the covariance at them are derived from `T_k` and the data bound of round `k - 1`
(`dirWire_node_moment`, `dirWire_hull_displacement_le`).  Conclusion: `T_k` for all `k ≤ K` and the nodal errors
`≤ ε_n` of every round `k < K`. -/
theorem dirWire_rounds_nodes (P : DirApproxParams) (kn : DirWireNodeConsts) (hκn : 0 ≤ kn.κ)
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
    (hmixed : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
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
    (hεnB : kn.κ * (32 * (1 + 1 / kn.c) * Real.sqrt (P.a * kn.p) *
      (632 * (12 * L) + Real.exp (-kn.c * kn.R ^ 2 / 8))) + (Oracle.queryScale P.a)⁻¹ * kn.δ1 ≤ εn)
    (hnode : ∀ k < K,
      (∀ q j' : Fin (N + 1), PosteriorExpMoment prior (dirWireNodeTime hN s h q j')
        (prev k (dirWireNodeTime hN s h q j')) kn.c kn.K) →
      ∀ q j' : Fin (N + 1),
        ‖F k (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) -
            Channel.posteriorMean prior (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))‖ ≤
          dirWireNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j'))) :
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
  refine dirWire_rounds_stagewise prior hN p hC hc0 hc1 z mhat F prev hprev0 hprevS κ Ec j0 εn K hκ hstart
    hcache hEc hEulerA hmixed hexp_start hexp_euler hAuxA hexp hδ' hrate hεn ?_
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
  have hb : dirWireNodeBound prior P kn (dirWireNodeTime hN s h q j') (prev k (dirWireNodeTime hN s h q j')) ≤ εn := by
    refine dirWire_nodeBound_le prior P kn hκn hcn0 _ _ ?_ hεnB
    rw [hprevk q j']; exact (hmom q j').2
  exact hn.trans hb

end NodeStage

end SqrtDiffusion.Algorithm.DirectApprox
