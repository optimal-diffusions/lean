import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgMeasurable
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgBridge
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertGood

/-!
# `main_upper_v3` with the forward KL program: conclusions, false acceptance events and the good set

Retarget of `DirApproxCertGood.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.2) to the slot type
`DirApproxV3KLSlot` (`cache | startCov | eulerCov l | node | auxCov | validation`; no mixed-time slot).

* `dirKLConclusion σ z sd`: the soundness conclusion certified at slot `σ` (virtual chain of `(z, sd)`):
  `cache`: `|m̂_s^cache − m_s(z)| ≤ E_c` (the raw score error, a side condition: no test);
  `startCov`: `|C_s(z)|_F ≤ 3κL_h`;
  `eulerCov l`: `|A_{u_j,z_j}|_F ≤ 11κL_h` at the quadrature point `j = l + 1` (the last slot is the Euler look-ahead point);
  `auxCov k p`: `|A|_F ≤ 11κL_h` at the executed auxiliary point;
  `node`, `validation`: no test.
* `dirKLKLConclusion z`: the forward KL certificate `KL(ν_{s,z} ‖ ν_{s+3h,Z^E(u₊)}) ≤ k₀` at the Euler look-ahead point.  It is a
  *separate* predicate with its own false acceptance event `dirKLKLFlag`: the forward KL test reads the arrays of all slots up to
  the last Euler slot, so its failure probability is a bound over the product of arrays (`docs/implementation/T5-v3-kl-chain.md`,
  Section 0, point 2), not a slice bound at the last slot.
* `dirKLFlag side σ`: the false acceptance event of a second moment slot (decision at the slot, side condition, conclusion fails).
* `dirKL_virtual_positiveTested`, `dirKL_positiveTested_of_good`: the conclusions of round `k` give
  `PositiveTrajectoryTestedExp` for the exact posteriors at the executed auxiliary points `dirApproxV3VAuxPoint`.

Everything here is deterministic.  Measurability, dependence and the union bound are in `DirApproxV3KLCertMeasure.lean`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-! ### The executed auxiliary point is the computed auxiliary point of the hull -/

section Points

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

theorem dirKL_auxPoint_eq_directComputed (k : ℕ) (p : HullIndex P.J) :
    dirApproxV3VAuxPoint P hJ s h score z sd k p =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxV3Cache score s z)
        (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score z sd k)) p := by
  unfold dirApproxV3VAuxPoint
  exact dirApproxAuxQueryPoint_eq_directComputed P hJ h z _ _ p

/-- The last Euler slot is the look-ahead point `(s + 3h, Z^E(u₊))` with scale `e^{3h}` (for `0 ≤ h`). -/
theorem dirKL_euler_last_scale (hh : 0 ≤ h) :
    dirApproxV3KLScale P h (Fin.last P.J).succ = Real.exp (3 * h) := by
  rw [Fin.succ_last]
  exact dirApproxV3KLScale_last P h hh

theorem dirKL_euler_last_point (hh : 0 ≤ h) (cache : EuclideanSpace ℝ ι) :
    dirApproxV3KLPoint P h z cache (Fin.last P.J).succ =
      Tests.cachedEulerPoint z cache (Real.exp (3 * h)) := by
  rw [Fin.succ_last]
  exact dirApproxV3KLPoint_last P h z cache hh

end Points

/-! ### Conclusions and false acceptance events -/

section Conclusion

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec k0 : ℝ)

/-- **The soundness conclusion certified at slot `σ`** (with `κ = P.κmom`, `L_h = P.L`; the virtual chain of `(z, sd)`). -/
def dirKLConclusion (σ : DirApproxV3KLSlot P) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) : Prop :=
  match σ with
  | .cache => ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ Ec
  | .startCov =>
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L)
  | .eulerCov l =>
      Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s z)
        (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ) ≤ 11 * (P.κmom * P.L)
  | .node _ _ _ => True
  | .auxCov k p =>
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s z)
        (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) ≤ 11 * (P.κmom * P.L)
  | .validation _ _ => True

/-- The forward KL conclusion at the Euler look-ahead point (a function of `z` alone: the cache is a raw evaluation). -/
def dirKLKLConclusion (z : EuclideanSpace ℝ ι) : Prop :=
  (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
    (Tests.cachedEulerPoint z (dirApproxV3Cache score s z) (Real.exp (3 * h))))).toReal ≤ k0

/-- The conclusion as a set of `(starting point, flat seeds)`. -/
def dirKLConclSet (σ : DirApproxV3KLSlot P) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | dirKLConclusion prior P hJ s h score Ec σ q.1 (dirApproxV3KLToSeeds q.2)}

/-- **The false acceptance event at slot `σ`**: the test closing at `σ` accepted, the side conditions hold, and the conclusion
fails. -/
def dirKLFlag (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (σ : DirApproxV3KLSlot P) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  dirApproxV3KLDecisionSet P hJ s h score σ ∩ side σ ∩ (dirKLConclSet prior P hJ s h score Ec σ)ᶜ

/-- **The false acceptance event of the forward KL test**: the KL test accepted, the side condition `klSide` holds, and the
forward KL certificate fails. -/
def dirKLKLFlag (klSide : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true} ∩ klSide ∩
    {q | ¬ dirKLKLConclusion prior s h score k0 q.1}

/-- The slots whose tests are used in round `k`: the cache, the starting test, the second moment tests at all Euler points
and the `2J²` auxiliary tests of round `k`. -/
def DirKLSlots (k : Fin P.K) (σ : DirApproxV3KLSlot P) : Prop :=
  σ = .cache ∨ σ = .startCov ∨ (∃ l, σ = .eulerCov l) ∨ ∃ p, σ = .auxCov k p

/-- Acceptance at a slot with the side conditions and no false acceptance gives the conclusion. -/
theorem dirKL_conclusion_of_good (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (σ : DirApproxV3KLSlot P)
    (hacc : q ∈ dirApproxV3KLDecisionSet P hJ s h score σ) (hside : q ∈ side σ)
    (hgood : q ∉ dirKLFlag prior P hJ s h score Ec side σ) :
    dirKLConclusion prior P hJ s h score Ec σ q.1 (dirApproxV3KLToSeeds q.2) := by
  by_contra hc
  exact hgood ⟨⟨hacc, hside⟩, hc⟩

/-- The forward KL test with its side condition and no false acceptance gives the forward KL certificate. -/
theorem dirKL_klConclusion_of_good (klSide : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hacc : dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true) (hside : q ∈ klSide)
    (hgood : q ∉ dirKLKLFlag prior P s h score k0 klSide) :
    dirKLKLConclusion prior s h score k0 q.1 := by
  by_contra hc
  exact hgood ⟨⟨hacc, hside⟩, hc⟩

end Conclusion

/-! ### The transfer on the virtual chain -/

section Virtual

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec k0 : ℝ)

/-- **Virtual chain transfer (deterministic).**  If the conclusions at the cache, starting, Euler (every quadrature point, in
particular the look-ahead point) and auxiliary slots of round `k` hold for the virtual chain of `(z, sd)`, and the forward KL
certificate holds, then, with the exponential moment bounds (exponent `θ`) of the exact posteriors, the auxiliary displacement
bound `r` and the margins of `dirKL_positiveTested_of_accepted`, the exact posteriors at the executed auxiliary points
`dirApproxV3VAuxPoint k p` satisfy `PositiveTrajectoryTestedExp θ`. -/
theorem dirKL_virtual_positiveTested (θ : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (k : Fin P.K) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hcache : dirKLConclusion prior P hJ s h score Ec .cache z sd)
    (hstart : dirKLConclusion prior P hJ s h score Ec .startCov z sd)
    (heuler : dirKLConclusion prior P hJ s h score Ec (.eulerCov (Fin.last P.J)) z sd)
    (hKL : dirKLKLConclusion prior s h score k0 z)
    (haux : ∀ p, dirKLConclusion prior P hJ s h score Ec (.auxCov k p) z sd)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s z θ D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) θ D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score z sd.toV3 k)) p‖ ≤ r) (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTestedExp prior θ s z (hullTestedTime s h)
      (fun p => dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) Lc D Q δ := by
  have hpt : ∀ p, dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxV3Cache score s z)
        (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score z sd.toV3 k)) p := fun p =>
    dirKL_auxPoint_eq_directComputed P hJ s h score z sd.toV3 k p
  have hfun : (fun p => dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxV3Cache score s z)
        (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score z sd.toV3 k)) := funext hpt
  rw [hfun]
  have heuler' : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s z)
      (Tests.cachedEulerPoint z (dirApproxV3Cache score s z) (Real.exp (3 * h))) ≤ 11 * (P.κmom * P.L) := by
    have := heuler
    simp only [dirKLConclusion] at this
    rwa [dirKL_euler_last_scale P h hh, dirKL_euler_last_point P h z hh _] at this
  refine dirKL_positiveTested_of_accepted prior θ s h P.Cstar P.ρ z (dirApproxV3Cache score s z)
    (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score z sd.toV3 k)) P.κmom P.L Ec k0 r Lc D Q δ rate
    hh h3 hstart hcache heuler' (fun p => by rw [← hpt p]; exact haux p) hKL hexp_start
    (fun p => by rw [← hpt p]; exact hexp_tested p) hshift hr hLc hcov hD hQ0 hQ hδ hrate hsum

variable (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
  (klSide : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))

/-- **The transfer outside the false acceptance events.**  Let `q = (z, f)` be a point at which the tests of round `k` (cache
side condition, starting, every Euler point, auxiliary) all accepted, the side conditions hold at these slots, and no false
acceptance event occurs at them; the forward KL test accepted with its side condition and no false acceptance.  Then
`PositiveTrajectoryTestedExp` holds for the exact posteriors at the executed auxiliary points (under the deterministic
hypotheses of `dirKL_virtual_positiveTested`). -/
theorem dirKL_positiveTested_of_good (θ : ℝ) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (k : Fin P.K)
    (hacc : ∀ σ, DirKLSlots P k σ → q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hside : ∀ σ, DirKLSlots P k σ → q ∈ side σ)
    (hgood : ∀ σ, DirKLSlots P k σ → q ∉ dirKLFlag prior P hJ s h score Ec side σ)
    (hKLacc : dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true)
    (hKLside : q ∈ klSide) (hKLgood : q ∉ dirKLKLFlag prior P s h score k0 klSide)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s q.1 θ D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k p) θ D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k)) p‖ ≤ r)
    (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTestedExp prior θ s q.1 (hullTestedTime s h)
      (fun p => dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k p) Lc D Q δ := by
  have hc : ∀ σ, DirKLSlots P k σ →
      dirKLConclusion prior P hJ s h score Ec σ q.1 (dirApproxV3KLToSeeds q.2) := fun σ hσ =>
    dirKL_conclusion_of_good prior P hJ s h score Ec side q σ (hacc σ hσ) (hside σ hσ) (hgood σ hσ)
  exact dirKL_virtual_positiveTested prior P hJ s h score Ec k0 θ q.1 (dirApproxV3KLToSeeds q.2) k hh h3
    (hc _ (Or.inl rfl)) (hc _ (Or.inr (Or.inl rfl)))
    (hc _ (Or.inr (Or.inr (Or.inl ⟨Fin.last P.J, rfl⟩))))
    (dirKL_klConclusion_of_good prior P s h score k0 klSide q hKLacc hKLside hKLgood)
    (fun p => hc _ (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩)))) r Lc D Q δ rate hexp_start hexp_tested hshift hr
    hLc hcov hD hQ0 hQ hδ hrate hsum

end Virtual

/-! ### The decisions are the statements of `Tests/` (hook for the Gaussian guarantees) -/

section Identification

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The statistic at the Euler point `j = l + 1` is `Tests.approxMomStatisticA` at the scale `v_j`, the point `z_j`, the anchor
`v_j m̂^cache` and the directions `G_{j,i}` (retained probe `i₀ = 0`). -/
theorem dirKL_eulerStat_eq (ha : 0 < P.a) (hJc : 0 < P.Jcov) (l : Fin (P.J + 1)) :
    dirApproxV3KLVEulerStat P s h score z sd l =
      Tests.approxMomStatisticA (Oracle.normalizedField score) s (dirApproxV3KLScale P h l.succ) P.a
        (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) (dirApproxV3Cache score s z) P.Jcov
        ⟨0, hJc⟩ (dirApproxV3KLDirs sd l.succ) := by
  unfold dirApproxV3KLVEulerStat dirApproxV3KLEulerRecordOf
  exact dirApproxMomentStatistic_antithetic (Oracle.normalizedField score) s _ P.a ha _ _ _ P.Jcov hJc _

/-- The statistic at the auxiliary point `(k, p)` is `Tests.approxMomStatisticA` at the scale `e^{3h}`, the executed auxiliary
point, the anchor `e^{3h} m̂^cache` and the directions `G = sd.auxGauss k p`. -/
theorem dirKL_auxStat_eq (hJ : 2 ≤ P.J) (ha : 0 < P.a) (hJc : 0 < P.Jcov) (k : ℕ) (p : HullIndex P.J) :
    dirApproxV3KLVAuxStat P s h score z sd hJ k p =
      Tests.approxMomStatisticA (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a
        (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z))
        (dirApproxV3Cache score s z) P.Jcov ⟨0, hJc⟩ (sd.auxGauss k p) := by
  unfold dirApproxV3KLVAuxStat
  have := dirApproxMomentStatistic_antithetic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a ha
    (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k p) (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z))
    (dirApproxV3Cache score s z) P.Jcov hJc (sd.auxGauss k p)
  rw [Real.log_exp (3 * h)] at this
  exact this

/-- The starting statistic is the antithetic covariance statistic with the cache as anchor. -/
theorem dirKL_startStat_eq (ha : 0 < P.a) :
    (dirApproxV3KLVStart P s score z sd).run.statistic =
      Tests.covarianceEstimateStatisticA (Oracle.normalizedField score) s P.a z (dirApproxV3Cache score s z) P.Jcov
        (dirApproxV3KLDirs sd 0) := by
  unfold dirApproxV3KLVStart
  exact dirApproxV3KL_startStatistic_eq P ha score s z _ sd

end Identification

end SqrtDiffusion.Algorithm.DirectApprox
