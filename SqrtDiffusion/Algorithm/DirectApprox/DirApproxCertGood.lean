import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgVirtual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertTransfer

/-!
# Direct route, certificate transfer: the good set of the two-test construction (virtual chain)

Manuscript: proof of `prop:predictor-certificate` (i) and `lem:propagation`, "New tests and certificates", for
the direct construction (`alg:approximate-coarse-step`: the executed posterior tests are the second moment
tests at `(s,z)`, at the Euler look-ahead point and at the `2J²` auxiliary points of each round, and the
mixed-time test).

This module links the deterministic transfer of `DirApproxCertTransfer.lean` to the actual program
of `DirApproxProg*.lean` through its *virtual chain* (`dirApproxVCache`, `dirApproxVEulerPoint`,
`dirApproxVAuxPoint`, `dirApproxDecision`):

* `dirCertConclusion σ`: the soundness conclusion certified by acceptance of the test closing at slot `σ`
  (`|C_s(z)|_F ≤ 3κL_h` and the cache error for `startCov`; `|A|_F ≤ 11κL_h` at the Euler and auxiliary
  points; `J(ν_{s,z}, ν_{s+3h,Z^E(u₊)}) ≤ j₀` for `mixed`);
* `dirCertFlag side σ`: the *false acceptance event* at `σ`: the test accepted, the side conditions `side σ`
  (prescribed score error bounds, anchor accuracy, localization; an arbitrary family here) hold, but the
  conclusion fails;
* `dirCert_virtual_positiveTested`: the conclusions at the prefix slots and the auxiliary slots of round `k`
  give `PositiveTrajectoryTested` for the exact posteriors at the virtual auxiliary points
  (`dirApproxVAuxPoint`), i.e. the hypothesis of `Posterior/DirectComputedCache*`;
* `dirCert_positiveTested_of_good`: the same outside the false acceptance events.

All of this is deterministic.  The measurability, dependence and union bound over the stages are in
`DirApproxCertGoodMeasure.lean`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

/-! ### The virtual auxiliary point is the computed auxiliary point of the hull -/

section Points
variable {ι : Type u} [Fintype ι]

/-- The auxiliary query point of the program is `directComputedAuxPoint` for the actual DCT coefficients. -/
theorem dirApproxAuxQueryPoint_eq_directComputed (P : DirApproxParams) (hJ : 2 ≤ P.J) (h : ℝ)
    (z m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι) (k : HullIndex P.J) :
    dirApproxAuxQueryPoint P hJ h z m values k =
      directComputedAuxPoint P.J h P.Cstar P.ρ z m (coarseCoefficient hJ values) k := by
  unfold dirApproxAuxQueryPoint directComputedAuxPoint
  simp only [Tests.cachedEulerPoint]
  congr 2
  push_cast
  ring

theorem dirCertAuxShift_eq (P : DirApproxParams) (hJ : 2 ≤ P.J) (h : ℝ)
    (z m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι) (k : HullIndex P.J) :
    dirApproxAuxQueryPoint P hJ h z m values k =
      Tests.cachedEulerPoint z m (Real.exp (3 * h)) +
        dirCertAuxShift P.J h P.Cstar P.ρ (coarseCoefficient hJ values) k := by
  rw [dirApproxAuxQueryPoint_eq_directComputed, directComputedAuxPoint_eq_euler_add]

end Points

/-! ### Conclusions and false acceptance events -/

section Conclusion

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec j0 : ℝ)

/-- **The soundness conclusion certified by acceptance of the test closing at slot `σ`.**  With
`κ = P.κmom`, `L_h = P.L`, the virtual cache and nominal points:
* `startCov`: `|C_s(z)|_F ≤ 3κL_h` and `|m̂^cache − m_s(z)| ≤ E_c`
  (`Tests.approxMomStart_gaussian_guarantee`);
* `eulerCov`, `auxCov k p`: `|A_{u₊,x}|_F ≤ 11κL_h` (`Tests.approxMom_gaussian_guarantee`);
* `mixed`: `J(ν_{s,z}, ν_{s+3h,Z^E(u₊)}) ≤ j₀` (`RetainedComparison.approxAsm_mixedTime_accepted`);
* the other slots carry no test. -/
def dirCertConclusion (σ : DirApproxSlot P) (z : EuclideanSpace ℝ ι)
    (sd : DirApproxCoarseSeeds P ι) : Prop :=
  match σ with
  | .startCov =>
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) ∧
        ‖dirApproxVCache P s score z sd - Channel.posteriorMean prior s z‖ ≤ Ec
  | .eulerCov =>
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
        (dirApproxVEulerPoint P s h score z sd) ≤ 11 * (P.κmom * P.L)
  | .mixed =>
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
        (dirApproxVEulerPoint P s h score z sd))).toReal ≤ j0
  | .node _ _ _ => True
  | .auxCov k p =>
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z sd)
        (dirApproxVAuxPoint P hJ s h score z sd k p) ≤ 11 * (P.κmom * P.L)
  | .validation _ _ => True

/-- The conclusion as a set of `(starting point, flat seeds)`. -/
def dirCertConclSet (σ : DirApproxSlot P) : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι) :=
  {q | dirCertConclusion prior P hJ s h score Ec j0 σ q.1 (dirApproxToSeeds q.2)}

/-- **The false acceptance event at slot `σ`**: the test accepted, the side conditions `side σ` hold, and
the conclusion fails. -/
def dirCertFlag (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))
    (σ : DirApproxSlot P) : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι) :=
  dirApproxDecisionSet P hJ s h score σ ∩ side σ ∩ (dirCertConclSet prior P hJ s h score Ec j0 σ)ᶜ

/-- The slots whose tests are used in round `k`: the starting test, the Euler look-ahead test, the
mixed-time test and the `2J²` auxiliary tests of round `k`. -/
def DirCertSlots (k : Fin P.K) (σ : DirApproxSlot P) : Prop :=
  σ = .startCov ∨ σ = .eulerCov ∨ σ = .mixed ∨ ∃ p, σ = .auxCov k p

/-- Acceptance at a slot with the side conditions and no false acceptance gives the conclusion. -/
theorem dirCert_conclusion_of_good (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (σ : DirApproxSlot P)
    (hacc : q ∈ dirApproxDecisionSet P hJ s h score σ) (hside : q ∈ side σ)
    (hgood : q ∉ dirCertFlag prior P hJ s h score Ec j0 side σ) :
    dirCertConclusion prior P hJ s h score Ec j0 σ q.1 (dirApproxToSeeds q.2) := by
  by_contra hc
  exact hgood ⟨⟨hacc, hside⟩, hc⟩

end Conclusion

/-! ### The transfer on the virtual chain -/

section Virtual

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec j0 : ℝ)

/-- **Virtual chain transfer (deterministic).**  If the conclusions at the starting, Euler, mixed-time and
auxiliary slots of round `k` hold for the virtual chain of `(z, sd)`, then, with the exponential moment
bounds of the exact posteriors, the auxiliary displacement bound `r` and the margins of
`dirCert_positiveTested_of_accepted`, the exact posteriors at the virtual auxiliary points
`dirApproxVAuxPoint k p` satisfy `PositiveTrajectoryTested` (the input of the direct computed hull). -/
theorem dirCert_virtual_positiveTested (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)
    (k : Fin P.K) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hstart : dirCertConclusion prior P hJ s h score Ec j0 .startCov z sd)
    (heuler : dirCertConclusion prior P hJ s h score Ec j0 .eulerCov z sd)
    (hmixed : dirCertConclusion prior P hJ s h score Ec j0 .mixed z sd)
    (haux : ∀ p, dirCertConclusion prior P hJ s h score Ec j0 (.auxCov k p) z sd)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s z (1 / 32) D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z sd k p) (1 / 32) D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score z sd k)) p‖ ≤ r) (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : j0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (fun p => dirApproxVAuxPoint P hJ s h score z sd k p) Lc D Q δ := by
  have hpt : ∀ p, dirApproxVAuxPoint P hJ s h score z sd k p =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxVCache P s score z sd)
        (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score z sd k)) p := fun p =>
    dirApproxAuxQueryPoint_eq_directComputed P hJ h z _ _ p
  have hfun : (fun p => dirApproxVAuxPoint P hJ s h score z sd k p) =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxVCache P s score z sd)
        (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score z sd k)) := funext hpt
  rw [hfun]
  refine dirCert_positiveTested_of_accepted prior s h P.Cstar P.ρ z (dirApproxVCache P s score z sd)
    (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score z sd k)) P.κmom P.L Ec j0 r Lc D Q δ rate
    hh h3 hstart.1 hstart.2 heuler (fun p => by rw [← hpt p]; exact haux p) hmixed hexp_start
    (fun p => by rw [← hpt p]; exact hexp_tested p) hshift hr hLc hcov hD hQ0 hQ hδ hrate hsum

variable (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))

/-- **The transfer outside the false acceptance events.**  Let `q = (z, f)` be a point at which the tests of
round `k` (starting, Euler, mixed-time, auxiliary) all accepted, the side conditions hold at these slots,
and no false acceptance event occurs at them.  Then `PositiveTrajectoryTested` holds for the exact
posteriors at the virtual auxiliary points (under the deterministic hypotheses of
`dirCert_virtual_positiveTested`). -/
theorem dirCert_positiveTested_of_good (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (k : Fin P.K)
    (hacc : ∀ σ, DirCertSlots P k σ → q ∈ dirApproxDecisionSet P hJ s h score σ)
    (hside : ∀ σ, DirCertSlots P k σ → q ∈ side σ)
    (hgood : ∀ σ, DirCertSlots P k σ → q ∉ dirCertFlag prior P hJ s h score Ec j0 side σ)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s q.1 (1 / 32) D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) k p) (1 / 32) D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score q.1 (dirApproxToSeeds q.2) k)) p‖ ≤ r)
    (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : j0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTested prior s q.1 (hullTestedTime s h)
      (fun p => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) k p) Lc D Q δ := by
  have hc : ∀ σ, DirCertSlots P k σ →
      dirCertConclusion prior P hJ s h score Ec j0 σ q.1 (dirApproxToSeeds q.2) := fun σ hσ =>
    dirCert_conclusion_of_good prior P hJ s h score Ec j0 side q σ (hacc σ hσ) (hside σ hσ) (hgood σ hσ)
  exact dirCert_virtual_positiveTested prior P hJ s h score Ec j0 q.1 (dirApproxToSeeds q.2) k hh h3
    (hc _ (Or.inl rfl)) (hc _ (Or.inr (Or.inl rfl))) (hc _ (Or.inr (Or.inr (Or.inl rfl))))
    (fun p => hc _ (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩)))) r Lc D Q δ rate hexp_start hexp_tested hshift hr
    hLc hcov hD hQ0 hQ hδ hrate hsum

end Virtual


/-! ### The decisions are decisions of `Tests.approxMomStatistic` (hook for the Gaussian guarantees) -/

section Identification

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- The program's moment statistic of a covariance run is `Tests.approxMomStatistic` with the computed
anchor and the retained first probe (`i₀ = 0`). -/
theorem dirCert_momentStatistic_eq (hc : 0 < P.Jcov) (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v : ℝ) (x g0 cache : EuclideanSpace ℝ ι)
    (gs : Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (a : ℝ) :
    dirApproxMomentStatistic v cache (Tests.runCovariance field (s + Real.log v) a x g0 P.Jcov gs) =
      Tests.approxMomStatistic field s v a x (Oracle.anchorEstimate field (s + Real.log v) a x g0)
        cache P.Jcov ⟨0, hc⟩ gs := by
  unfold dirApproxMomentStatistic dirApproxFirstProbe Tests.approxMomStatistic
    Tests.approxMomRetainedProbe
  simp only [hc, dite_true]
  rfl

/-- The statistic at the Euler look-ahead point is `Tests.approxMomStatistic` with the computed anchor. -/
theorem dirCert_eulerStat_eq (hc : 0 < P.Jcov) :
    dirApproxVEulerStat P s h score z sd =
      Tests.approxMomStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a
        (dirApproxVEulerPoint P s h score z sd)
        (Oracle.anchorEstimate (Oracle.normalizedField score) (s + 3 * h) P.a
          (dirApproxVEulerPoint P s h score z sd) sd.eulerCov.1)
        (dirApproxVCache P s score z sd) P.Jcov ⟨0, hc⟩ sd.eulerCov.2 := by
  have := dirCert_momentStatistic_eq P s hc (Oracle.normalizedField score) (Real.exp (3 * h))
    (dirApproxVEulerPoint P s h score z sd) sd.eulerCov.1
    (dirApproxVCache P s score z sd) sd.eulerCov.2 P.a
  rw [Real.log_exp] at this
  exact this

/-- The statistic at the auxiliary point `(k, p)` is `Tests.approxMomStatistic` with the computed anchor. -/
theorem dirCert_auxStat_eq (hc : 0 < P.Jcov) (k : ℕ) (p : HullIndex P.J) :
    dirApproxVAuxStat P hJ s h score z sd k p =
      Tests.approxMomStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a
        (dirApproxVAuxPoint P hJ s h score z sd k p)
        (Oracle.anchorEstimate (Oracle.normalizedField score) (s + 3 * h) P.a
          (dirApproxVAuxPoint P hJ s h score z sd k p) (sd.auxCov k p).1)
        (dirApproxVCache P s score z sd) P.Jcov ⟨0, hc⟩ (sd.auxCov k p).2 := by
  have := dirCert_momentStatistic_eq P s hc (Oracle.normalizedField score) (Real.exp (3 * h))
    (dirApproxVAuxPoint P hJ s h score z sd k p) (sd.auxCov k p).1
    (dirApproxVCache P s score z sd) (sd.auxCov k p).2 P.a
  rw [Real.log_exp] at this
  exact this

/-- The starting statistic is the covariance statistic with the computed anchor. -/
theorem dirCert_startStat_eq :
    (dirApproxVStart P s score z sd).run.statistic =
      Tests.covarianceEstimateStatistic (Oracle.normalizedField score) s P.a z
        (Oracle.anchorEstimate (Oracle.normalizedField score) s P.a z sd.startCov.1) P.Jcov
        sd.startCov.2 := rfl

end Identification

end SqrtDiffusion.Algorithm.DirectApprox
