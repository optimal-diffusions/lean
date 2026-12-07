import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompResidual

/-! # Completeness (iii) of `prop:predictor-certificate` for the direct coarse step: deterministic assembly

`dirApprox_completeness_accepted`: the actual coarse step (`dirApproxCoarsePotential`, whose `run` is
`run_dirApproxCoarseProgram`) is accepted, i.e. every executed test accepts and residual validation accepts, from

1. the same side conditions as in the soundness analysis at each executed test (localization
   `PosteriorExpMoment`, prescribed score errors `DirPropMomScore`, the mixed-time `η_mix` bound);
2. the draws of the tests lying outside their exceptional sets (`dirPropMomBad`, `dirPropMixedBad`): these are
   the only *probabilistic* inputs, with the masses `dirPropMomBad_measure_le`, `dirPropMixedBad_measure_le`;
3. the completeness bounds of the exact quantities at the computed nominal points: `|C_s(z)|_F ≤ κL/4`,
   `|A|_F ≤ κL/20` at the Euler point and at the auxiliary points of every round, the Jeffreys divergence
   `≤ j_c` with `j_c + e B_src + η_mix ≤ κ_mix ℓ_mix`; `dirComp_euler_target_le`, `dirComp_mixed_jeffreys_le`
   (`DirApproxCompTransfer`) produce the Euler and mixed bounds from the exact-score Euler point;
4. the residual stage (`DirApproxResidualCompHyp`): the exact-score nodal residual `r`
   (`exactCoarseTrajectory_hexact`, unweakened), `hsum` (`DirApproxSchedData.hsum_of_prefactor`), the per-round
   nodal estimate errors `ε_e`, the Lipschitz bound along computed-exact segments, the validation estimate errors.

Nothing here derives the hypotheses of items 1, 3 (auxiliary points) and 4 (nodal errors, `hLip`) from the
prescribed score error assumption: that is the induction of `lem:propagation` (domination, ordered propagation).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Tests
open SqrtDiffusion.Predictor
universe u

variable {ι : Type u} [Fintype ι]

/-- **The residual-stage hypotheses of completeness** (`dirApproxResidualDecision_of_exact`): the number of
rounds is `K + 1`, the cache has error `ε_e`, the nodal estimate errors of the rounds `k ≤ K` are at most
`ε_e`, `L` is a Lipschitz constant of the exact posterior mean between the computed and the exact-score
iterates, `r` bounds the exact-score residual at every panel point, the validation estimates have error `ε_est`
and `hsum` holds. -/
structure DirApproxResidualCompHyp (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (sd : DirApproxCoarseSeeds P ι) (K : ℕ) (L εe r CL Cest εest : ℝ) : Prop where
  hK : P.K = K + 1
  hκres : P.κres = approxResidualKappa CL P.Nval
  hL : 0 ≤ L
  hεe : 0 ≤ εe
  hm : ‖dirApproxVCache P s score z sd - Channel.posteriorMean prior s z‖ ≤ εe
  hestn : ∀ k ≤ K, ∀ i j : Fin P.J,
    ‖dirApproxRowField hJ s h P.a score sd.rounds k (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
          (dirApproxRowField hJ s h P.a score sd.rounds) k (directCoarseNode hJ s h (i, j))) -
      Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
          (dirApproxRowField hJ s h P.a score sd.rounds) k (directCoarseNode hJ s h (i, j)))‖ ≤ εe
  hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
    ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
          (dirApproxRowField hJ s h P.a score sd.rounds) k u) -
        Channel.posteriorMean prior u
          (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u)‖ ≤
      L * ‖dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
          (dirApproxRowField hJ s h P.a score sd.rounds) k u -
        directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
          (Channel.posteriorMean prior) k u‖
  hκ : 4 * h * L < 1
  hexact : ∀ q : Fin P.J, ∀ t ∈ directCoarsePanel P.J s h q, ∀ d : EuclideanSpace ℝ ι,
    HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
      (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel P.J s h q) t →
    ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
      (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r
  hε : 0 < P.ε
  hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)
  hCest : 16 * CL ≤ Cest
  hest : εest ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1))
  hsum : r + (Real.exp h * εe + lebesgueLog (P.J - 1) * ((1 + Real.exp h) * εe + L *
        (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
      L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
    P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1))
  hmval : ∀ i j,
    ‖dirApproxGridValues .coarse P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h z (dirApproxVCache P s score z sd)
          (dirApproxCoarseStoredRecurrence hJ s h z (dirApproxVCache P s score z sd) P.a score
            sd.rounds (K + 1))) score sd.residual i j -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (dirApproxValPoint hJ hNv s h z (dirApproxVCache P s score z sd)
          (dirApproxCoarseStoredRecurrence hJ s h z (dirApproxVCache P s score z sd) P.a score
            sd.rounds (K + 1)) i j)‖ ≤ εest

theorem DirApproxResidualCompHyp.decision {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
    {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
    {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {z : EuclideanSpace ℝ ι}
    {sd : DirApproxCoarseSeeds P ι} {K : ℕ} {L εe r CL Cest εest : ℝ}
    (H : DirApproxResidualCompHyp prior P hJ hNv s h score z sd K L εe r CL Cest εest) (hh : 0 < h) :
    dirApproxResidualDecision P hJ hNv s h score z sd = true :=
  dirApproxResidualDecision_of_exact prior P hJ hNv s h hh score z sd K H.hK H.hκres H.hL H.hεe H.hm
    H.hestn H.hLip H.hκ H.hexact H.hε H.hCL H.hCest H.hest H.hsum H.hmval

section Assembly
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxCoarseSeeds P ι)

/-- **Completeness (iii), deterministic assembly for the direct coarse step.**  See the module docstring for the
hypotheses.  The conclusion is the acceptance of the actual coarse step: every executed test accepts and
residual validation accepts (`dirApprox_accepted_iff`). -/
theorem dirApprox_completeness_accepted (km : DirPropConsts) (kk : DirPropMixedConsts)
    (hG : DirPropMomGuards P km) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    -- the starting test
    (hlocS : PosteriorExpMoment prior s z (1 / 32) km.K)
    (hsideS : DirPropMomScore prior P km (Oracle.normalizedField score) s z sd.startCov)
    (hgoodS : sd.startCov ∉ dirPropMomBad prior P km (Oracle.normalizedField score) s z ⟨0, hG.hJ⟩)
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      P.κmom * P.L / 4)
    -- the Euler look-ahead test
    (hlocE : PosteriorExpMoment prior (s + 3 * h) (dirApproxVEulerPoint P s h score z sd) (1 / 32) km.K)
    (hsideE : DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) sd.eulerCov)
    (hgoodE : sd.eulerCov ∉ dirPropMomBad prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) ⟨0, hG.hJ⟩)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
      (dirApproxVEulerPoint P s h score z sd) ≤ P.κmom * P.L / 20)
    -- the mixed-time test
    (jc : ℝ)
    (hgoodM : sd.mixed ∉ dirPropMixedBad prior s h (P := P) (k := kk) z (dirApproxVCache P s score z sd))
    (hscoreM : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a sd.mixed -
      exactMixedTimeStatistic prior s z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a
        sd.mixed| ≤ kk.ηmix)
    (hjcM : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd))).toReal ≤ jc)
    (hmarginM : jc + Real.exp 1 * mixedTimeSourceBudget h kk.p kk.c0 kk.C0 kk.rate kk.D kk.Lcov +
      kk.ηmix ≤ P.κmix * P.ℓmix)
    -- the second moment tests at the auxiliary points of every round
    (hlocA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      PosteriorExpMoment prior (s + 3 * h) (dirApproxVAuxPoint P hJ s h score z sd k p) (1 / 32) km.K)
    (hsideA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint P hJ s h score z sd k p) (sd.auxCov k p))
    (hgoodA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      sd.auxCov k p ∉ dirPropMomBad prior P km (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint P hJ s h score z sd k p) ⟨0, hG.hJ⟩)
    (hAA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
        (dirApproxVAuxPoint P hJ s h score z sd k p) ≤ P.κmom * P.L / 20)
    -- residual validation
    (K : ℕ) (L εe r CL Cest εest : ℝ)
    (hres : DirApproxResidualCompHyp prior P hJ hNv s h score z sd K L εe r CL Cest εest) :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).accepted = true := by
  rw [dirApprox_accepted_iff]
  refine ⟨?_, hres.decision hh⟩
  rw [dirApprox_forall_decision_iff]
  refine ⟨⟨(dirComp_decision_startCov hJ s h score z sd hG hlocS hsideS hgoodS hCS).1,
    dirComp_decision_eulerCov hJ s h score z sd hG hh.le h3 hlocE hsideE hgoodE hAE,
    dirComp_decision_mixed hJ s h score z sd kk jc hgoodM hscoreM hjcM hmarginM⟩, ?_⟩
  intro k hk p
  exact dirComp_decision_auxCov hJ s h score z sd hG hh.le h3 k p (hlocA k hk p) (hsideA k hk p)
    (hgoodA k hk p) (hAA k hk p)

/-- The same for the run of the program (`run_dirApproxCoarseProgram`). -/
theorem dirApprox_completeness_run_accepted (km : DirPropConsts) (kk : DirPropMixedConsts)
    (hG : DirPropMomGuards P km) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hlocS : PosteriorExpMoment prior s z (1 / 32) km.K)
    (hsideS : DirPropMomScore prior P km (Oracle.normalizedField score) s z sd.startCov)
    (hgoodS : sd.startCov ∉ dirPropMomBad prior P km (Oracle.normalizedField score) s z ⟨0, hG.hJ⟩)
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      P.κmom * P.L / 4)
    (hlocE : PosteriorExpMoment prior (s + 3 * h) (dirApproxVEulerPoint P s h score z sd) (1 / 32) km.K)
    (hsideE : DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) sd.eulerCov)
    (hgoodE : sd.eulerCov ∉ dirPropMomBad prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd) ⟨0, hG.hJ⟩)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
      (dirApproxVEulerPoint P s h score z sd) ≤ P.κmom * P.L / 20)
    (jc : ℝ)
    (hgoodM : sd.mixed ∉ dirPropMixedBad prior s h (P := P) (k := kk) z (dirApproxVCache P s score z sd))
    (hscoreM : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a sd.mixed -
      exactMixedTimeStatistic prior s z (dirApproxVCache P s score z sd) (Real.exp (3 * h)) P.a
        sd.mixed| ≤ kk.ηmix)
    (hjcM : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd))).toReal ≤ jc)
    (hmarginM : jc + Real.exp 1 * mixedTimeSourceBudget h kk.p kk.c0 kk.C0 kk.rate kk.D kk.Lcov +
      kk.ηmix ≤ P.κmix * P.ℓmix)
    (hlocA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      PosteriorExpMoment prior (s + 3 * h) (dirApproxVAuxPoint P hJ s h score z sd k p) (1 / 32) km.K)
    (hsideA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint P hJ s h score z sd k p) (sd.auxCov k p))
    (hgoodA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      sd.auxCov k p ∉ dirPropMomBad prior P km (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint P hJ s h score z sd k p) ⟨0, hG.hJ⟩)
    (hAA : ∀ k, k < P.K → ∀ p : Posterior.HullIndex P.J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
        (dirApproxVAuxPoint P hJ s h score z sd k p) ≤ P.κmom * P.L / 20)
    (K : ℕ) (L εe r CL Cest εest : ℝ)
    (hres : DirApproxResidualCompHyp prior P hJ hNv s h score z sd K L εe r CL Cest εest) :
    (ScoreProgram.run score (dirApproxCoarseProgram P hJ hNv s h z sd)).1.accepted = true := by
  rw [run_dirApproxCoarseProgram P hJ hNv s h z sd score hG.ha]
  exact dirApprox_completeness_accepted prior P hJ hNv s h score z sd km kk hG hh h3 hlocS hsideS hgoodS hCS
    hlocE hsideE hgoodE hAE jc hgoodM hscoreM hjcM hmarginM hlocA hsideA hgoodA hAA K L εe r CL Cest εest hres

end Assembly
end SqrtDiffusion.Algorithm.DirectApprox
