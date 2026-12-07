import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgVirtual
import SqrtDiffusion.Algorithm.Execution.ApproxStepMeasurable
import SqrtDiffusion.Algorithm.Execution.CoarseDataMeasurable
import SqrtDiffusion.Tests.CovarianceScoreHistory

/-! # `main_upper_v3`: measurability of the coarse step

For a jointly measurable score and measurable starting point and draws (on any measurable space `Ω`), every statistic and
decision of the v3 coarse step is measurable: the cache `m̂_s(z)` (a function of the starting point alone), the cache-centred
covariance statistics and retained first probes, the second moment statistics, the mixed-time statistic, the stored curve after `k`
rounds (forward estimates at distinct nodes), the auxiliary points and decisions, the residual statistic, the decision and the
stored predictor of the step, and every decision of the virtual chain on `E × flat seeds`.  Measurability of the raw trace is
not proved.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor MeasureTheory
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u
variable {ι : Type u} [Fintype ι]

/-- The measurability hypotheses on the draws: every coordinate is a measurable function of the point of the underlying space
`Ω` (the history). -/
structure DirApproxV3SeedsMeasurable {Ω : Type*} [MeasurableSpace Ω] (P : DirApproxParams)
    (sd : Ω → DirApproxV3Seeds P ι) : Prop where
  startCov : Measurable (fun ω => (sd ω).startCov)
  eulerCov : Measurable (fun ω => (sd ω).eulerCov)
  mixed : Measurable (fun ω => (sd ω).mixed)
  rounds : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j)
  auxCov : ∀ k p, Measurable (fun ω => (sd ω).auxCov k p)
  residual : ∀ i j, Measurable (fun ω => (sd ω).residual i j)

variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

include hscore

/-! ### Forward estimates and cache-centred covariance runs -/

/-- The forward estimate `m̂^est` at a measurable nominal point, centre and Gaussian is measurable. -/
theorem dirApproxV3Measurable_forwardEstimate (u a : ℝ) {x c g : Ω → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hc : Measurable c) (hg : Measurable g) :
    Measurable (fun ω => Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a (x ω) (c ω)
      (g ω)) :=
  Tests.measurable_covarianceHistoryProbeEstimate (Oracle.normalizedField score) u a x c g hx hc hg
    ((Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id))

/-- The cache `m̂_s(z)` is measurable in the starting point. -/
theorem dirApproxV3Measurable_cache (s : ℝ) {z : Ω → EuclideanSpace ℝ ι} (hz : Measurable z) :
    Measurable (fun ω => dirApproxV3Cache score s (z ω)) :=
  (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)

/-- The statistic `Ŝ_cov` of a cache-centred covariance run is measurable. -/
theorem dirApproxV3Measurable_covStatistic (u a : ℝ) (Jc : ℕ) {x c : Ω → EuclideanSpace ℝ ι}
    {gs : Ω → Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : Measurable x) (hc : Measurable c) (hg : Measurable gs) :
    Measurable (fun ω => (Tests.runCovarianceCached (Oracle.normalizedField score) u a (x ω) (c ω) Jc
      (gs ω)).statistic) := by
  have hi (i : Fin Jc) : Measurable (fun ω => gs ω i) := (measurable_pi_apply i).comp hg
  have h1 (i : Fin Jc) : Measurable (fun ω => Tests.covarianceProbeEstimate
      (Oracle.normalizedField score) u a (x ω) (c ω) (gs ω i).1) :=
    dirApproxV3Measurable_forwardEstimate score hscore u a hx hc (measurable_fst.comp (hi i))
  have h2 (i : Fin Jc) : Measurable (fun ω => Tests.covarianceProbeEstimate
      (Oracle.normalizedField score) u a (x ω) (c ω) (gs ω i).2) :=
    dirApproxV3Measurable_forwardEstimate score hscore u a hx hc (measurable_snd.comp (hi i))
  have e : (fun ω => (Tests.runCovarianceCached (Oracle.normalizedField score) u a (x ω) (c ω) Jc
      (gs ω)).statistic) = fun ω => Real.sqrt ((Jc : ℝ)⁻¹ * ∑ i : Fin Jc,
        ‖(Real.sqrt (2 * a))⁻¹ • (Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a (x ω)
          (c ω) (gs ω i).1 - Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a (x ω)
          (c ω) (gs ω i).2)‖ ^ 2) := by
    funext ω
    rw [Tests.runCovarianceCached_statistic]
    rfl
  rw [e]
  refine Measurable.sqrt (Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _)
  exact (((h1 i).sub (h2 i)).const_smul (Real.sqrt (2 * a))⁻¹).norm.pow_const 2

/-- The retained first positive probe of a cache-centred covariance run is measurable. -/
theorem dirApproxV3Measurable_firstProbe (u a : ℝ) (Jc : ℕ) {x c : Ω → EuclideanSpace ℝ ι}
    {gs : Ω → Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : Measurable x) (hc : Measurable c) (hg : Measurable gs) :
    Measurable (fun ω => dirApproxFirstProbe
      (Tests.runCovarianceCached (Oracle.normalizedField score) u a (x ω) (c ω) Jc (gs ω))) := by
  by_cases hJc : 0 < Jc
  · simp only [dirApproxFirstProbe, hJc, dite_true]
    exact dirApproxV3Measurable_forwardEstimate score hscore u a hx hc
      (measurable_fst.comp ((measurable_pi_apply (⟨0, hJc⟩ : Fin Jc)).comp hg))
  · have : ∀ ω, dirApproxFirstProbe
        (Tests.runCovarianceCached (Oracle.normalizedField score) u a (x ω) (c ω) Jc (gs ω)) = 0 := by
      intro ω
      simp [dirApproxFirstProbe, hJc]
    simp only [this]
    exact measurable_const

/-- The second moment statistic of a cache-centred covariance run is measurable for a measurable cache. -/
theorem dirApproxV3Measurable_momentStatistic (u a v : ℝ) (Jc : ℕ) {x c cache : Ω → EuclideanSpace ℝ ι}
    {gs : Ω → Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : Measurable x) (hc : Measurable c) (hcache : Measurable cache) (hg : Measurable gs) :
    Measurable (fun ω => dirApproxMomentStatistic v (cache ω)
      (Tests.runCovarianceCached (Oracle.normalizedField score) u a (x ω) (c ω) Jc (gs ω))) := by
  unfold dirApproxMomentStatistic
  have hs := dirApproxV3Measurable_covStatistic score hscore u a Jc hx hc hg
  have hp := dirApproxV3Measurable_firstProbe score hscore u a Jc hx hc hg
  exact (hs.const_mul _).add (((hp.const_smul v⁻¹).sub hcache).norm.pow_const 2)

/-! ### Picard rounds -/

section Rounds
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (a : ℝ) {z m : Ω → EuclideanSpace ℝ ι}

/-- Every centered nodal estimate of a round is measurable. -/
theorem dirApproxV3Measurable_roundData {st : Ω → CoarseStored J ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st) {g : Ω → Fin J → Fin J → EuclideanSpace ℝ ι}
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => dirApproxV3RoundData hJ s h (z ω) (m ω) a score (st ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  unfold dirApproxV3RoundData dirApproxV3GridValues dirApproxV3GridValue dirApproxNodePoint
  have hgo := hg (dirApproxOwner i j).1 (dirApproxOwner i j).2
  have he := dirApproxV3Measurable_forwardEstimate score hscore
    (coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) a
    (measurable_coarseStoredEval hJ s h
      (coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) hz hm hst)
    (hm.const_smul (Real.exp (coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2 - s))) hgo
  exact he.sub (hm.const_smul (Real.exp (coarseNode hJ s h i j - s)))

variable {g : Ω → ℕ → Fin J → Fin J → EuclideanSpace ℝ ι}

/-- **The stored curve after `K` rounds is measurable** in the starting point, the cache and the Gaussians. -/
theorem dirApproxV3Measurable_storedRecurrence (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) :
    Measurable (fun ω => dirApproxV3StoredRecurrence hJ s h (z ω) (m ω) a score (g ω) K) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    exact measurable_someCoarse (dirApproxV3Measurable_roundData score hscore hJ s h a hz hm ih
      (fun i j => hg K i j))

end Rounds

/-! ### Auxiliary points and tests -/

section Aux
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {z m : Ω → EuclideanSpace ℝ ι}

/-- The decision of the second moment test at one auxiliary point is measurable. -/
theorem dirApproxV3Measurable_auxAccept {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hgc : Measurable gc) (k : Posterior.HullIndex P.J) :
    Measurable (fun ω => dirApproxV3AuxAccept P h (m ω)
      (dirApproxV3AuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score (gc ω) k)) := by
  have hx : Measurable (fun ω => dirApproxAuxQueryPoint P hJ h (z ω) (m ω) (d ω) k) := by
    unfold dirApproxAuxQueryPoint Tests.cachedEulerPoint
    exact (hz.add (hm.const_smul (_ : ℝ))).add
      ((measurable_coarseCoefficient hJ hd k.1.1 k.1.2).const_smul (_ : ℝ))
  have hmom := dirApproxV3Measurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hx (c := fun ω => dirApproxV3LookAheadCenter h (m ω))
    (by unfold dirApproxV3LookAheadCenter; exact hm.const_smul (Real.exp (3 * h))) hm hgc
  exact approxMeasurable_accepts hmom P.κmom P.L

/-- The pass flag of a whole auxiliary block is measurable. -/
theorem dirApproxV3Measurable_auxBlockFlag {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hgc : ∀ p, Measurable (fun ω => gc ω p)) :
    Measurable (fun ω => (dirApproxV3AuxBlockPotential P hJ s h (z ω) (m ω) (d ω) score (gc ω)).1) := by
  unfold dirApproxV3AuxBlockPotential
  exact dirApproxMeasurable_untilRejectFlag (fun ω => dirApproxV3AuxAccept P h (m ω)) (2 * P.J ^ 2)
    (fun l ω => dirApproxV3AuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score
      (gc ω ((coarseAuxOrdinal P.J).symm l)) ((coarseAuxOrdinal P.J).symm l))
    (fun l => dirApproxV3Measurable_auxAccept score hscore P hJ s h hz hm hd (hgc _) _)

end Aux

/-! ### The loop -/

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {sd : Ω → DirApproxV3Seeds P ι}

/-- **The pass flag and the stored curve of the loop are measurable** in the starting point, the cache and all draws, for every
measurable stored curve before the first round. -/
theorem dirApproxV3Measurable_loop (hz : Measurable z) (hm : Measurable m)
    (hr : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j))
    (hac : ∀ k p, Measurable (fun ω => (sd ω).auxCov k p)) (n : ℕ) :
    ∀ (k₀ : ℕ) (previous : Ω → CoarseStored P.J ι), Measurable previous →
      Measurable (fun ω => (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
        (previous ω)).1) ∧
      Measurable (fun ω => (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
        (previous ω)).2.1) := by
  induction n with
  | zero =>
    intro k₀ previous hp
    exact ⟨measurable_const, hp⟩
  | succ n ih =>
    intro k₀ previous hp
    have hd : Measurable (fun ω => dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
        ((sd ω).rounds k₀)) :=
      dirApproxV3Measurable_roundData score hscore hJ s h P.a hz hm hp
        (g := fun ω => (sd ω).rounds k₀) (fun i j => hr k₀ i j)
    have hflag := dirApproxV3Measurable_auxBlockFlag score hscore P hJ s h hz hm hd
      (gc := fun ω => (sd ω).auxCov k₀) (fun p => hac k₀ p)
    have hset : MeasurableSet {ω | (dirApproxV3AuxBlockPotential P hJ s h (z ω) (m ω)
        (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
        ((sd ω).auxCov k₀)).1 = true} := hflag (measurableSet_singleton true)
    have ht := ih (k₀ + 1) (fun ω => some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score
      (previous ω) ((sd ω).rounds k₀))) (measurable_someCoarse hd)
    refine ⟨?_, ?_⟩
    · have e : (fun ω => (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).1) = fun ω =>
          if (dirApproxV3AuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxCov k₀)).1 = true then
            (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).1
          else false := by
        funext ω
        simp only [dirApproxV3LoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.1 measurable_const
    · have e : (fun ω => (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).2.1) = fun ω =>
          if (dirApproxV3AuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxCov k₀)).1 = true then
            (dirApproxV3LoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).2.1
          else some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
            ((sd ω).rounds k₀)) := by
        funext ω
        simp only [dirApproxV3LoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.2 (measurable_someCoarse hd)

end Loop

/-! ### Residual validation -/

section Residual
variable {J : ℕ} (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {st : Ω → CoarseStored J ι}

/-- **The residual statistic of the interpreted v3 validation is measurable** in the starting point, the cache, the stored
candidate and the validation draws. -/
theorem dirApproxV3Measurable_residualStatistic (a : ℝ) (hz : Measurable z) (hm : Measurable m)
    (hst : Measurable st) {g : Ω → Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι}
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => (dirApproxV3ResidualPotentialRecord hJ hNv s h (z ω) (m ω) (st ω) a score
      (g ω)).statistic) := by
  unfold dirApproxV3ResidualPotentialRecord
  refine approxMeasurable_residualStatistic
    (dZ := fun ω => dirApproxValDerivative hJ hNv s h (m ω) (st ω))
    (mhat := fun ω => dirApproxV3GridValues s (m ω) a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h (z ω) (m ω) (st ω)) score (g ω)) ?_ ?_
  · intro i j
    exact dirApproxMeasurable_candidateDerivative hJ s h hm hst i _
  · intro i j
    unfold dirApproxV3GridValues dirApproxV3GridValue dirApproxValPoint
    have hgo := hg (dirApproxOwner i j).1 (dirApproxOwner i j).2
    exact dirApproxV3Measurable_forwardEstimate score hscore
      (dirApproxValNode hNv s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) a
      (measurable_coarseStoredEval hJ s h
        (dirApproxValNode hNv s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) hz hm hst)
      (hm.const_smul (Real.exp (dirApproxValNode hNv s h (dirApproxOwner i j).1
        (dirApproxOwner i j).2 - s))) hgo

end Residual

/-! ### The coarse step -/

section Step
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  {z : Ω → EuclideanSpace ℝ ι} {sd : Ω → DirApproxV3Seeds P ι}

/-- **The decision of the v3 coarse local step is measurable** in the starting point and in every Gaussian draw. -/
theorem dirApproxV3Measurable_coarse_accepted (hz : Measurable z) (hsd : DirApproxV3SeedsMeasurable P sd) :
    Measurable (fun ω => (dirApproxV3CoarsePotential P hJ hNv s h (z ω) (sd ω) score).accepted) := by
  have hc := dirApproxV3Measurable_cache score hscore s hz
  have hzE : Measurable (fun ω => Tests.cachedEulerPoint (z ω) (dirApproxV3Cache score s (z ω))
      (Real.exp (3 * h))) := approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) hz hc
  have hloop := dirApproxV3Measurable_loop score hscore P hJ s h (z := z)
    (m := fun ω => dirApproxV3Cache score s (z ω)) (sd := sd)
    hz hc hsd.rounds hsd.auxCov P.K 0 (fun _ => none) measurable_const
  have hres := dirApproxV3Measurable_residualStatistic score hscore hJ hNv s h P.a hz hc hloop.2
    (g := fun ω => (sd ω).residual) hsd.residual
  have h0 := dirApproxV3Measurable_covStatistic score hscore s P.a P.Jcov hz hc hsd.startCov
  have h1 := dirApproxV3Measurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hzE (c := fun ω => dirApproxV3LookAheadCenter h (dirApproxV3Cache score s (z ω)))
    (by unfold dirApproxV3LookAheadCenter; exact hc.const_smul (Real.exp (3 * h))) hc hsd.eulerCov
  have hmix : Measurable (fun ω => (approxMixedRecordOf score s (z ω)
      (dirApproxV3Cache score s (z ω)) (Real.exp (3 * h)) P.a (sd ω).mixed).statistic) :=
    approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h)) P.a hz hc hsd.mixed
  have hflag := hloop.1
  rw [show (fun ω => (dirApproxV3CoarsePotential P hJ hNv s h (z ω) (sd ω) score).accepted) = _ from
    funext fun ω => dirApproxV3CoarsePotential_accepted_eq P hJ hNv s h (z ω) (sd ω) score]
  have hs (S : Ω → ℝ) (hS : Measurable S) (κ ℓ : ℝ) :
      MeasurableSet {ω | approxAccepts (S ω) κ ℓ = true} :=
    (approxMeasurable_accepts hS κ ℓ) (measurableSet_singleton true)
  refine Measurable.ite (hs _ h0 _ _) (Measurable.ite (hs _ h1 _ _)
    (Measurable.ite (hs _ hmix _ _) ?_ measurable_const) measurable_const) measurable_const
  exact Measurable.ite (hflag (measurableSet_singleton true))
    (approxMeasurable_accepts hres P.κres P.ε) measurable_const

/-- **The stored predictor returned by the v3 coarse step is measurable**: it is the curve of the loop if every prefix test
accepted, and the Euler tag otherwise. -/
theorem dirApproxV3Measurable_coarse_stored (hz : Measurable z) (hsd : DirApproxV3SeedsMeasurable P sd) :
    Measurable (fun ω => (dirApproxV3CoarsePotential P hJ hNv s h (z ω) (sd ω) score).stored) := by
  have hc := dirApproxV3Measurable_cache score hscore s hz
  have hzE : Measurable (fun ω => Tests.cachedEulerPoint (z ω) (dirApproxV3Cache score s (z ω))
      (Real.exp (3 * h))) := approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) hz hc
  have hloop := dirApproxV3Measurable_loop score hscore P hJ s h (z := z)
    (m := fun ω => dirApproxV3Cache score s (z ω)) (sd := sd)
    hz hc hsd.rounds hsd.auxCov P.K 0 (fun _ => none) measurable_const
  have h0 := dirApproxV3Measurable_covStatistic score hscore s P.a P.Jcov hz hc hsd.startCov
  have h1 := dirApproxV3Measurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hzE (c := fun ω => dirApproxV3LookAheadCenter h (dirApproxV3Cache score s (z ω)))
    (by unfold dirApproxV3LookAheadCenter; exact hc.const_smul (Real.exp (3 * h))) hc hsd.eulerCov
  have hmix : Measurable (fun ω => (approxMixedRecordOf score s (z ω)
      (dirApproxV3Cache score s (z ω)) (Real.exp (3 * h)) P.a (sd ω).mixed).statistic) :=
    approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h)) P.a hz hc hsd.mixed
  rw [show (fun ω => (dirApproxV3CoarsePotential P hJ hNv s h (z ω) (sd ω) score).stored) = _ from
    funext fun ω => dirApproxV3CoarsePotential_stored_eq P hJ hNv s h (z ω) (sd ω) score]
  have hs (S : Ω → ℝ) (hS : Measurable S) (κ ℓ : ℝ) :
      MeasurableSet {ω | approxAccepts (S ω) κ ℓ = true} :=
    (approxMeasurable_accepts hS κ ℓ) (measurableSet_singleton true)
  exact Measurable.ite (hs _ h0 _ _) (Measurable.ite (hs _ h1 _ _)
    (Measurable.ite (hs _ hmix _ _) hloop.2 measurable_const) measurable_const) measurable_const

end Step

/-! ### Flat seeds: decisions, reach, stored predictor on `E × flat seeds` -/

section Flat
variable (P : DirApproxParams)

omit score hscore in
theorem dirApproxV3_measurable_toSeeds_field {F : Ω → DirApproxV3Flat P ι} (hF : Measurable F)
    (σ : DirApproxV3Slot P) : Measurable (fun ω => F ω σ) :=
  (measurable_pi_apply σ).comp hF

omit score hscore in
/-- **The actual seeds are measurable in the flat seed family.** -/
theorem dirApproxV3_seedsMeasurable {F : Ω → DirApproxV3Flat P ι} (hF : Measurable F) :
    DirApproxV3SeedsMeasurable P (fun ω => dirApproxV3ToSeeds (F ω)) where
  startCov := dirApproxV3_measurable_toSeeds_field P hF .startCov
  eulerCov := dirApproxV3_measurable_toSeeds_field P hF .eulerCov
  mixed := dirApproxV3_measurable_toSeeds_field P hF .mixed
  rounds k i j := by
    by_cases hk : k < P.K
    · simp only [dirApproxV3ToSeeds, hk, dite_true]
      exact dirApproxV3_measurable_toSeeds_field P hF (.node ⟨k, hk⟩ i j)
    · simp only [dirApproxV3ToSeeds, hk, dite_false]
      exact measurable_const
  auxCov k p := by
    by_cases hk : k < P.K
    · simp only [dirApproxV3ToSeeds, hk, dite_true]
      exact dirApproxV3_measurable_toSeeds_field P hF (.auxCov ⟨k, hk⟩ p)
    · simp only [dirApproxV3ToSeeds, hk, dite_false]
      exact measurable_const
  residual i j := dirApproxV3_measurable_toSeeds_field P hF (.validation i j)

variable (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)

omit hJ hNv score hscore in
theorem dirApproxV3_seedsMeasurable_prod :
    DirApproxV3SeedsMeasurable P (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => dirApproxV3ToSeeds q.2) :=
  dirApproxV3_seedsMeasurable P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => q.2) measurable_snd

/-- **The decision of the coarse step is measurable on `E × flat seeds`.** -/
theorem dirApproxV3_measurable_accepted :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      (dirApproxV3CoarsePotential P hJ hNv s h q.1 (dirApproxV3ToSeeds q.2) score).accepted) :=
  dirApproxV3Measurable_coarse_accepted score hscore P hJ hNv s h
    (z := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => q.1)
    (sd := fun q => dirApproxV3ToSeeds q.2) measurable_fst (dirApproxV3_seedsMeasurable_prod P)

include hscore in
/-- **The stored predictor of the coarse step is measurable on `E × flat seeds`.** -/
theorem dirApproxV3_measurable_stored :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      (dirApproxV3CoarsePotential P hJ hNv s h q.1 (dirApproxV3ToSeeds q.2) score).stored) :=
  dirApproxV3Measurable_coarse_stored score hscore P hJ hNv s h
    (z := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => q.1)
    (sd := fun q => dirApproxV3ToSeeds q.2) measurable_fst (dirApproxV3_seedsMeasurable_prod P)

include hscore in
/-- **Every decision of the virtual chain is measurable on `E × flat seeds`.** -/
theorem dirApproxV3_measurable_decision (σ : DirApproxV3Slot P) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      dirApproxV3Decision P hJ s h score q.1 (dirApproxV3ToSeeds q.2) σ) := by
  have hsd := dirApproxV3_seedsMeasurable_prod (P := P) (ι := ι)
  have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => dirApproxV3Cache score s q.1) :=
    dirApproxV3Measurable_cache score hscore s measurable_fst
  have hzE : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      dirApproxV3VEulerPoint s h score q.1) :=
    approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) measurable_fst hc
  have hcen : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) := by
    unfold dirApproxV3LookAheadCenter
    exact hc.const_smul (Real.exp (3 * h))
  cases σ with
  | cache => exact measurable_const
  | startCov =>
    exact approxMeasurable_accepts (dirApproxV3Measurable_covStatistic score hscore s P.a P.Jcov
      measurable_fst hc hsd.startCov) _ _
  | eulerCov =>
    exact approxMeasurable_accepts (dirApproxV3Measurable_momentStatistic score hscore (s + 3 * h) P.a
      (Real.exp (3 * h)) P.Jcov hzE hcen hc hsd.eulerCov) _ _
  | mixed =>
    exact approxMeasurable_accepts (approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h))
      P.a measurable_fst hc hsd.mixed) _ _
  | node k i j => exact measurable_const
  | auxCov kk p =>
    have hrd : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
        dirApproxV3VRoundData P hJ s h score q.1 (dirApproxV3ToSeeds q.2) kk) :=
      dirApproxV3Measurable_roundData score hscore hJ s h P.a measurable_fst hc
        (dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
          (g := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => (dirApproxV3ToSeeds q.2).rounds)
          (fun k i j => hsd.rounds k i j) kk)
        (g := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => (dirApproxV3ToSeeds q.2).rounds kk)
        (fun i j => hsd.rounds kk i j)
    have hx : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
        dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3ToSeeds q.2) kk p) := by
      unfold dirApproxV3VAuxPoint dirApproxAuxQueryPoint Tests.cachedEulerPoint
      exact (measurable_fst.add (hc.const_smul (Real.exp (3 * h) - 1))).add
        ((measurable_coarseCoefficient hJ hrd p.1.1 p.1.2).const_smul
          (Posterior.hullAuxSign p.2 * (P.Cstar * h * (P.J : ℝ) ^ 2 * P.ρ ^ p.1.2.val)))
    exact approxMeasurable_accepts (dirApproxV3Measurable_momentStatistic score hscore (s + 3 * h) P.a
      (Real.exp (3 * h)) P.Jcov hx hcen hc (hsd.auxCov kk p)) _ _
  | validation i j => exact measurable_const

include hscore in
theorem dirApproxV3_measurableSet_decisionSet (σ : DirApproxV3Slot P) :
    MeasurableSet (dirApproxV3DecisionSet P hJ s h score σ) :=
  dirApproxV3_measurable_decision score hscore P hJ s h σ (measurableSet_singleton true)

include hscore in
theorem dirApproxV3_measurableSet_reach (σ : DirApproxV3Slot P) :
    MeasurableSet (dirApproxV3Reach P hJ s h score σ) := by
  have : dirApproxV3Reach P hJ s h score σ =
      ⋂ τ : DirApproxV3Slot P, ⋂ (_ : τ < σ), dirApproxV3DecisionSet P hJ s h score τ := by
    ext q; simp [dirApproxV3Reach]
  rw [this]
  exact MeasurableSet.iInter fun τ => MeasurableSet.iInter fun _ =>
    dirApproxV3_measurableSet_decisionSet score hscore P hJ s h τ

include hscore in
/-- The residual decision is measurable on `E × flat seeds`. -/
theorem dirApproxV3_measurable_residualDecision :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      dirApproxV3ResidualDecision P hJ hNv s h score q.1 (dirApproxV3ToSeeds q.2)) := by
  have hsd := dirApproxV3_seedsMeasurable_prod (P := P) (ι := ι)
  have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => dirApproxV3Cache score s q.1) :=
    dirApproxV3Measurable_cache score hscore s measurable_fst
  have hst : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι =>
      dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3ToSeeds q.2) P.K) :=
    dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
      (g := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => (dirApproxV3ToSeeds q.2).rounds)
      (fun k i j => hsd.rounds k i j) P.K
  have hres := dirApproxV3Measurable_residualStatistic score hscore hJ hNv s h P.a measurable_fst hc hst
    (g := fun q : EuclideanSpace ℝ ι × DirApproxV3Flat P ι => (dirApproxV3ToSeeds q.2).residual)
    hsd.residual
  exact approxMeasurable_accepts hres P.κres P.ε

end Flat

end SqrtDiffusion.Algorithm.Execution
