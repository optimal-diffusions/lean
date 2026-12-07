import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAux
import SqrtDiffusion.Predictor.DirectResidual

/-!
# Direct route, propagation: the deterministic induction over the Picard rounds

Manuscript: `predictor_approximate_scores.tex`, `lem:propagation`, paragraphs "Nodal estimates for the next
update", "Displacements and coefficients" and "New tests and certificates", on the direct construction.

The induction is over the rounds of the coarse step.  Write `arr k` for the Chebyshev coefficient array of the
centered nodal data of round `k - 1` (`arr 0 = 0`, `arr (k+1) = dirResCoeff (F k) (prev k)`); the iterate
`prev k` is the Euler curve plus the hull displacement of `arr k` on every panel.  The posterior tests at the
`2 J²` computed auxiliary points of `arr k` certify `prev k`
(`PositiveTrajectoryTested … (directComputedAuxPoint … (arr k))`).

* `dirProp_auxShift_le`: nodal data of size `B` give the auxiliary displacement `2 C_* e^{c_ρ} J² h B` from the
  Euler look-ahead point (the Chebyshev coefficient bound `ρ_J^r |c_r| ≤ 2 e^{c_ρ} ‖f‖`).
* `dirProp_round_shift_le`: **one step.**  The tests certifying `prev k`, the cache error and the nodal estimate
  errors `≤ ε_n` of round `k` bound the centered nodal data of round `k` by
  `B = 2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n` (`dirRes_data_bound_of_previous`) and therefore the auxiliary
  displacement of `arr (k+1)` by `r = 2 C_* e^{c_ρ} J² h B`, uniformly in `k`.
* `dirProp_rounds_tested_of_scale`: **the induction.**  If the tests at the auxiliary points of `arr (k+1)`
  accepted with their soundness conclusions (`|A|_F ≤ 11 κ L`), the exponential moment bounds hold there, and the
  nodal estimate errors of every round `k < K` are at most `ε_n`, then `PositiveTrajectoryTested` holds for
  `arr k` with the *same* constants `(12 L, 16 𝔡₁, Q, δ)` for every `k ≤ K`.

Everything is deterministic; the tests, exponential moments and nodal estimate errors are hypotheses, supplied
outside the first exception by `DirApproxPropStage.lean` (tests) and the score error assumption
(`T5-direct-propagation.md`).  The Lipschitz hypothesis `hLip` of the stability lemmas is **not** needed here:
the data bound comes from the hull along the previous iterate, not from comparison with the exact-score
iterate.  The program-level identification `arr (k+1) = coarseCoefficient (dirApproxVRoundData k)` is
`coarseCoefficient_eq_lobatto` (`DirResProgram.lean`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes

section Shift

variable {ι : Type*} [Fintype ι]

/-- **Auxiliary displacement from the nodal data.**  If every centered nodal datum of every panel has norm at
most `B`, the displacement `± C_* h J² ρ_J^r c_{ι,r}` of every auxiliary point from the Euler look-ahead point
has norm at most `2 C_* e^{c_ρ} J² h B`. -/
theorem dirProp_auxShift_le {N : ℕ} (hN : 0 < N) {h Cstar cρ B : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ) (v : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι)
    (hv : ∀ i j, ‖v i j‖ ≤ B) (k : HullIndex (N + 1)) :
    ‖dirCertAuxShift (N + 1) h Cstar (rhoJ cρ (N + 1)) (dirApproxCoefficient v) k‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hv 0 0)
  have hvi : ‖v k.1.1‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr (hv k.1.1)
  unfold dirCertAuxShift
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_hullAuxSign, one_mul]
  have hρ1 := one_le_rhoJ hc (N + 1)
  have hpow : rhoJ cρ (N + 1) ^ (k.1.2 : ℕ) ≤ Real.exp cρ :=
    rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (by have := k.1.2.isLt; omega)
  have hcoef := norm_lobattoChebyshevCoefficient_le_two hN (v k.1.1) k.1.2
  have hcoefB : ‖dirApproxCoefficient v k.1.1 k.1.2‖ ≤ 2 * B := hcoef.trans (by linarith)
  have hJJ : (((N + 1) * (N + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [abs_of_nonneg (by have := zero_le_one.trans hρ1; positivity)]
  rw [hJJ]
  have hcoef0 : 0 ≤ ‖dirApproxCoefficient v k.1.1 k.1.2‖ := norm_nonneg _
  calc ((N + 1 : ℕ) : ℝ) ^ 2 * (h * Cstar * rhoJ cρ (N + 1) ^ (k.1.2 : ℕ)) *
        ‖dirApproxCoefficient v k.1.1 k.1.2‖
      ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (h * Cstar * Real.exp cρ) * (2 * B) := by gcongr
    _ = _ := by ring

end Shift

section Step

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
  (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)
  {z mhat : EuclideanSpace ℝ ι} {Ec εn : ℝ}

include p in
/-- **One step of the induction.**  The tests certifying the previous iterate (for the coefficient array `d'`),
the cache error and the nodal estimate errors `≤ ε_n` of the round field `F` along `previous` bound the
auxiliary displacement of the next coefficient array `dirResCoeff … F previous` by
`2 C_* e^{c_ρ} J² h (2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n)`. -/
theorem dirProp_round_shift_le {δ : ℝ} (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ coarseTrajectoryDelta (N + 1) b h L Cstar)
    {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat d') (12 * L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
    (hprev : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q,
      previous t = directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d' q t)
    (hest : ∀ q j : Fin (N + 1),
      ‖F (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn) (k : HullIndex (N + 1)) :
    ‖dirCertAuxShift (N + 1) h Cstar (rhoJ cρ (N + 1)) (dirResCoeff hN s h mhat F previous) k‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
          2 * Ec + εn) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hdata := dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2
    hT hmhat (p.computed_tilt_guard hδ0 hδ hEc) (p.computed_epsilon_sq_guard hδ0 hδ hEc) hprev hest
  have := dirProp_auxShift_le hN (Cstar := Cstar) (cρ := cρ) p.step_pos.le (by linarith) hc0 (dirResData hN s h mhat F previous) hdata k
  exact this

end Step

section Induction

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}

/-- **The coefficient arrays of the rounds** (`arr 0 = 0`, `arr (k+1)` = coefficients of the centered nodal
data of round `k`). -/
def dirPropArr (s h : ℝ) (mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι) :
    ℕ → Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι
  | 0 => fun _ _ => 0
  | k + 1 => dirResCoeff hN s h mhat (F k) (prev k)

/-- The iterate `prev k` is the Euler curve plus the hull displacement of `arr k`, on every panel. -/
theorem dirProp_prev_eq_hull (hh : 0 < h) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (k : ℕ) (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q) :
    prev k t = directEulerCurve s z mhat t +
      hullRealDisplacement (N + 1) s h (dirPropArr hN s h mhat F prev k) q t := by
  cases k with
  | zero =>
    rw [hprev0]
    exact dirRes_euler_eq_hull_zero (s := s) (h := h) (z := z) (mhat := mhat) q t
  | succ j =>
    rw [hprevS j]
    exact dirRes_update_eq_euler_add_hull hN s h mhat z hh (F j) (prev j) q ht

variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

include p in
/-- **The induction over the rounds** (deterministic).  Let `F k` be the field of round `k` (the realized
estimates) and `prev k` its previous iterate (`prev 0` the computed Euler curve, `prev (k+1)` the update of
round `k`).  Suppose

* the starting test, the Euler look-ahead test and the mixed-time test accepted with their soundness conclusions
  (`|C_s(z)|_F ≤ 3κL`, cache error `E_c`, `|A|_F ≤ 11κL` at the Euler point, `J ≤ j₀`), with the exponential
  moment bounds at `(s,z)` and at the Euler point;
* for every round `k < K` the auxiliary tests of `arr (k+1)` accepted (`|A|_F ≤ 11κL` at its `2 J²` points) with
  the exponential moment bounds there;
* the nodal estimate errors of every round `k < K` along `prev k` are at most `ε_n`;
* the numerical margins on `r = 2 C_* e^{c_ρ} J² h (2 √(128 C(2) Q (12 L)) + 2E_c + ε_n)`.

Then the exact posteriors at the computed auxiliary points of `arr k` satisfy `PositiveTrajectoryTested` with
`(12 L, 16 𝔡₁, Q, δ)` for every `k ≤ K`, `δ = coarseTrajectoryDelta`. -/
theorem dirProp_rounds_tested_of_scale (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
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
    (hest : ∀ k < K, ∀ q j : Fin (N + 1),
      ‖F k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (prev k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (prev k (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn)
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
    (hεn : 0 ≤ εn) :
    ∀ k ≤ K, PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev k))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar) := by
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr0 : 0 ≤ 2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
        2 * Ec + εn) := by
    have := p.step_pos.le
    have : (0 : ℝ) ≤ Cstar := by linarith
    positivity
  have hδ0 := p.delta_nonneg
  -- the base case: the zero array
  have hzero : ∀ pt : HullIndex (N + 1),
      directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev 0) pt =
        Tests.cachedEulerPoint z mhat (Real.exp (3 * h)) := by
    intro pt
    rw [directComputedAuxPoint_eq_euler_add]
    simp [dirPropArr, dirCertAuxShift]
  have hbase : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (dirPropArr hN s h mhat F prev 0))
      (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar) := by
    refine dirCert_positiveTested_of_scale prior p s (rhoJ cρ (N + 1)) z mhat _ κ Ec j0 0
      p.computed_three_h_le_log_two hκ hstart hcache hEulerA (fun pt => by rw [hzero pt]; exact hEulerA)
      hmixed hexp_start (fun pt => by rw [hzero pt]; exact hexp_euler)
      (fun pt => by simp [dirPropArr, dirCertAuxShift]) le_rfl ?_ ?_
    · have := hδ
      linarith
    · have hs : 0 ≤ Real.sqrt (11 * (κ * L)) := Real.sqrt_nonneg _
      have h1 := mul_nonneg hr0 hs
      have h2 := mul_nonneg hr0 hEc0
      nlinarith
  intro k hk
  induction k with
  | zero => exact hbase
  | succ j ih =>
    have hjK : j < K := hk
    have hT := ih hjK.le
    set r := 2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L)) +
        2 * Ec + εn) with hr
    have hshift := fun pt => dirProp_round_shift_le prior hN p (s := s) (z := z) (mhat := mhat) (Ec := Ec)
      (εn := εn) hC hc0 hc1 hδ0 le_rfl hT hcache hEc
      (F := F j) (previous := prev j)
      (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z mhat F prev hprev0 hprevS j q ht)
      (hest j hjK) pt
    exact dirCert_positiveTested_of_scale prior p s (rhoJ cρ (N + 1)) z mhat _ κ Ec j0 r
      p.computed_three_h_le_log_two hκ hstart hcache hEulerA (hAuxA j hjK) hmixed hexp_start (hexp j hjK)
      hshift hr0 hδ hrate

end Induction

end SqrtDiffusion.Algorithm.DirectApprox
