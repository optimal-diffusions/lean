import SqrtDiffusion.Parameters.DirApproxCompMargins
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompAssembly
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxSchedGuards
import SqrtDiffusion.Algorithm.DirectApprox.SchedBridgeCertificates
import SqrtDiffusion.Parameters.DirApproxCompTests

/-! # Completeness (iii) under `eq:schedule`: numerics and exact residual discharged

For `S : DirApproxSchedData` and a coarse step `h_f ≤ h ≤ h_c` this file instantiates `DirApproxResidualCompHyp`
at `schedParams S h`:

* `schedComp_hexact`: the exact-score residual `r = prefactor J³ √d₁/(26/25)^J` of the comparison candidate
  `Z^{P,⋆}` (`exactCoarseTrajectory_hexact` for `schedBridgeExact`, via `schedBridge_window`), under the good prefix
  `ExactCoarseTrajectoryGoodPrefix` of the exact-score construction (a hypothesis);
* `schedResidualCompHyp`: all numerical fields (`hκres`, `hκ`, `hε`, `hCL`, `hCest`, `hest`, `hsum`) are proved from
  the calibration (`DirApproxSchedData`, `DirApproxCompBounds`); the remaining fields are the analytic inputs
  (cache error, per-round nodal estimate errors, Lipschitz bound, exact-score residual, validation estimate
  errors), exactly those of the manuscript's proof of (iii).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Tests
open SqrtDiffusion.Predictor DirApproxSchedData

section Exact
variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **`hexact` for the schedule**: the exact-score comparison candidate has residual at most
`prefactor J³ √d₁/(26/25)^J` on every panel, from the good prefix of the exact-score construction. -/
theorem schedComp_hexact {H : Type*} (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin S.data.d))
    (g0 g1 : H → Fin S.J → EuclideanSpace ℝ (Fin S.data.d))
    (gs : H → Fin S.J → HullIndex S.J → Fin S.J → EuclideanSpace ℝ (Fin S.data.d)) (w : H)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hg : ExactCoarseTrajectoryGoodPrefix (schedBridgeExact S.c S.data) S.X.Cstar prior s h z g0 g1 gs
      S.J w) :
    ∀ q : Fin S.J, ∀ t ∈ directCoarsePanel S.J s h q, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard S.sched.common.two_le_J s h (z w)
        (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior) S.J) d
        (directCoarsePanel S.J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard S.sched.common.two_le_J s h (z w)
        (Channel.posteriorMean prior s (z w)) (Channel.posteriorMean prior) S.J t)‖ ≤
        directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J := by
  intro q t ht d hd
  have hw := S.sched.schedBridge_window (schedBridgeExact S.c S.data) hlo hhi
  exact exactCoarseTrajectory_hexact (schedBridgeExact S.c S.data) S.X.Cstar prior s h z g0 g1 gs
    S.coarseCal S.X.Cstar_ge hw.1 hw.2 w hg q ht d hd

end Exact


section Residual
variable (S : DirApproxSchedData) (hB : DirApproxCompBounds S.A)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

theorem schedParams_two_le_J (h : ℝ) : 2 ≤ (schedParams S h).J := S.sched.common.two_le_J

theorem schedParams_Nval_pos (h : ℝ) : 0 < (schedParams S h).Nval := by
  have : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval
  show 0 < S.Jval - 1
  omega

include hB in
/-- **All numerical fields of `DirApproxResidualCompHyp` under `eq:schedule`.**  Inputs (analytic, from the
induction of `lem:propagation` and the prescribed score error): the cache error, the per-round nodal estimate
errors, the Lipschitz bound, the exact-score residual `r` (see `schedComp_hexact`), the validation estimate
errors.  `ε_e = ε_est = K_est E_h`, `L ≤ 8000 L_h`, `r` at most the unweakened prefactor bound. -/
theorem schedResidualCompHyp {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC)
    (s : ℝ) (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (z : EuclideanSpace ℝ (Fin S.data.d)) (sd : DirApproxCoarseSeeds (schedParams S h) (Fin S.data.d))
    (K : ℕ) (hKJ : S.J = K + 1) {L r : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 8000 * S.tol h)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hm : ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤
      S.epsN h)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (schedParams S h).J,
      ‖dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds k
          (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j)))‖ ≤ S.epsN h)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u -
          directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hexact : ∀ q : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h q,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1)) d
        (directCoarsePanel (schedParams S h).J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse (schedParams S h).a
          (dirApproxValNode (schedParams_Nval_pos S h) s h)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1))) score sd.residual i j -
        Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1)) i j)‖ ≤ S.epsN h) :
    DirApproxResidualCompHyp prior (schedParams S h) (schedParams_two_le_J S h)
      (schedParams_Nval_pos S h) s h score z sd K L (S.epsN h) r S.A.CL S.A.Cest (S.epsN h) := by
  have hJval : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval
  have hJp : 0 < S.J := S.sched.common.J_pos
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hhL := S.h_mul_L_le_small hh hL
  refine
    { hK := by show S.J = K + 1; exact hKJ
      hκres := rfl
      hL := hL0
      hεe := S.epsN_nonneg h
      hm := hm
      hestn := hestn
      hLip := hLip
      hκ := ?_
      hexact := hexact
      hε := S.sched.epsilon_pos h
      hCL := ?_
      hCest := S.A.Cest_ge
      hest := ?_
      hsum := ?_
      hmval := hmval }
  · linarith
  · rw [hNvcast]
    exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  · rw [hNvcast]
    exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  · have := S.hsum_of_prefactor hB (N := S.J - 1) (Nv := (schedParams S h).Nval) (by omega) (by show S.Jval - 1 + 1 = S.Jval; omega) hh hhi hL0 hL hr
    exact this

end Residual


section Final
variable (S : DirApproxSchedData) (hB : DirApproxCompBounds S.A)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

include hB in
/-- **Completeness (iii) of `prop:predictor-certificate` for the direct coarse step under `eq:schedule`
(deterministic part).**  For a coarse step size `h_f ≤ h ≤ h_c` (so `P = schedParams S h`), the actual coarse step is
accepted, from

* the completeness bounds at the computed nominal points of the executed tests (`hCS`, `hAE`, `hAA`; for the
  Euler point `dirComp_euler_target_le` + `DirApproxSchedData.euler_margin` turn the manuscript's
  covariance/mean displacement hypotheses at the exact Euler point into `hAE`),
* the mixed-time Jeffreys divergence at the computed Euler point `≤ 2 θ c/𝔏₂` with `2 θ c ≤ 1/8`
  (`dirComp_mixed_jeffreys_le` produces it from the exact-score divergence and the variance hypothesis),
* the draws lying outside the exceptional sets and satisfying the prescribed score error side conditions
  (probabilistic inputs, masses `dirPropMomBad_measure_le`, `dirPropMixedBad_measure_le`),
* the residual stage (`DirApproxResidualCompHyp` through `schedResidualCompHyp`: numerical fields proved).

The margins `hmarginM`, `hsum`, `hε`, `hCL`, `hCest`, `hest`, `hκ` of the proof are not hypotheses: they are
`mixed_margin`, `hsum_of_prefactor`, ... under `DirApproxCompBounds S.A` and `1 ≤ κ_mix`. -/
theorem dirApprox_completeness_sched (hκmix : 1 ≤ S.X.κmix) {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (z : EuclideanSpace ℝ (Fin S.data.d)) (sd : DirApproxCoarseSeeds (schedParams S h) (Fin S.data.d))
    -- the starting test
    (hlocS : PosteriorExpMoment prior s z (1 / 32) (schedPropConsts S h).K)
    (hsideS : DirPropMomScore prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) s z sd.startCov)
    (hgoodS : sd.startCov ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) s z ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    -- the Euler look-ahead test
    (hlocE : PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) (1 / 32) (schedPropConsts S h).K)
    (hsideE : DirPropMomScore prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) sd.eulerCov)
    (hgoodE : sd.eulerCov ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h))
      (dirApproxVCache (schedParams S h) s score z sd)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) ≤
        (schedParams S h).κmom * (schedParams S h).L / 20)
    -- the mixed-time test
    (θc : ℝ) (hθc : 2 * θc ≤ 1 / 8)
    (hgoodM : sd.mixed ∉ dirPropMixedBad prior s h (P := schedParams S h) (k := schedMixedConsts S h) z
      (dirApproxVCache (schedParams S h) s score z sd))
    (hscoreM : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache (schedParams S h) s score z sd) (Real.exp (3 * h)) (schedParams S h).a sd.mixed -
      exactMixedTimeStatistic prior s z (dirApproxVCache (schedParams S h) s score z sd) (Real.exp (3 * h))
        (schedParams S h).a sd.mixed| ≤ (schedMixedConsts S h).ηmix)
    (hjcM : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd))).toReal ≤ 2 * θc / S.L2)
    -- the auxiliary points of every round
    (hlocA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      PosteriorExpMoment prior (s + 3 * h)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p) (1 / 32)
        (schedPropConsts S h).K)
    (hsideA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      DirPropMomScore prior (schedParams S h) (schedPropConsts S h) (Oracle.normalizedField score)
        (s + 3 * h) (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p)
        (sd.auxCov k p))
    (hgoodA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      sd.auxCov k p ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
        (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p)
        ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hAA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache (schedParams S h) s score z sd)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    -- the residual stage
    (K : ℕ) (hKJ : S.J = K + 1) {L r : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 8000 * S.tol h)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (schedParams S h).J,
      ‖dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds k
          (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j)))‖ ≤ S.epsN h)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u -
          directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hexact : ∀ q : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h q,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1)) d
        (directCoarsePanel (schedParams S h).J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse (schedParams S h).a
          (dirApproxValNode (schedParams_Nval_pos S h) s h)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1))) score sd.residual i j -
        Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1)) i j)‖ ≤ S.epsN h) :
    (dirApproxCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
      sd score).accepted = true := by
  have hmom := SchedGuards.momGuards S hhi
  have h3 : 3 * h ≤ Real.log 2 := S.three_h_le_log_two hlo hhi
  have hmarg := S.mixed_margin hκmix hh hhi hθc
  have hstart := dirComp_decision_startCov (prior := prior) (schedParams_two_le_J S h) s h score z sd hmom hlocS
    hsideS hgoodS hCS
  have hm : ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤ S.epsN h :=
    (show ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤ S.Ec h from
      hstart.2).trans (S.Ec_le_epsN hB.Kest_ge hhi)
  exact dirApprox_completeness_accepted prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score z sd (schedPropConsts S h) (schedMixedConsts S h) hmom hh h3
    hlocS hsideS hgoodS hCS hlocE hsideE hgoodE hAE (2 * θc / S.L2) hgoodM hscoreM hjcM hmarg hlocA hsideA
    hgoodA hAA K L (S.epsN h) r S.A.CL S.A.Cest (S.epsN h)
    (schedResidualCompHyp S hB prior hh hhi s score z sd K hKJ hL0 hL hr hm hestn hLip hexact hmval)

end Final

end SqrtDiffusion.Algorithm.DirectApprox
