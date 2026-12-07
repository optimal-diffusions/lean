import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgNoninterference
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgFine
import SqrtDiffusion.Algorithm.Execution.ApproxStepMeasurable
import SqrtDiffusion.Algorithm.Execution.CoarseDataMeasurable
import SqrtDiffusion.Algorithm.Execution.FinePredictorMeasurable

/-! # Measurability of the approximate coarse and fine steps (direct mesh)

For a jointly measurable score and a measurable starting point and measurable draws (on any measurable space
`Ω`), every statistic and decision of the direct coarse step is measurable: the cache (the first positive probe
of the starting test, which is a coarse estimate with the test's anchor draw and first probe draw), the
second moment statistics, the mixed-time statistic, the auxiliary points and decisions, the stored curve after
`k` rounds, the nominal points and estimates of every Picard and validation slot, the residual statistic, and
the final decision and stored predictor of the coarse step (`dirApproxMeasurable_coarse_accepted`,
`dirApproxMeasurable_coarse_stored`).  The returned stored curve of the fine step is measurable
(`dirApproxMeasurable_fine_result`, `dirApproxMeasurable_fineStoredRecurrence`).  Measurability of the raw trace is not proved.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The measurability hypotheses on the draws: every coordinate is a measurable function of the point of the
underlying space `Ω` (the history). -/
structure DirApproxSeedsMeasurable {Ω : Type*} [MeasurableSpace Ω] (P : DirApproxParams)
    (sd : Ω → DirApproxCoarseSeeds P ι) : Prop where
  startCov : Measurable (fun ω => (sd ω).startCov)
  eulerCov : Measurable (fun ω => (sd ω).eulerCov)
  mixed : Measurable (fun ω => (sd ω).mixed)
  rounds : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j)
  auxCov : ∀ k p, Measurable (fun ω => (sd ω).auxCov k p)
  residual : ∀ i j, Measurable (fun ω => (sd ω).residual i j)

variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

/-! ### The cache: the first positive probe -/

/-- With the computed anchor, the first positive probe of a covariance run is the coarse estimate at the
nominal point with the anchor draw `G₀` and the first probe draw `G₁`: the cache is `m̂^est(s, z)` of the
starting test, computed from its own draws. -/
theorem dirApproxFirstProbe_eq_coarseEstimate (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u a : ℝ) (x g0 : EuclideanSpace ℝ ι) (Jc : ℕ)
    (gs : Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hJc : 0 < Jc) :
    dirApproxFirstProbe (Tests.runCovariance field u a x g0 Jc gs) =
      Oracle.coarseEstimate field u a x g0 (gs ⟨0, hJc⟩).1 :=
  dirApproxFirstProbe_runCovariance field u a x g0 Jc gs hJc

include hscore

/-- The first positive probe of an interpreted covariance run is measurable in the nominal point and the
draws. -/
theorem dirApproxMeasurable_firstProbe (u a : ℝ) (Jc : ℕ) {x : Ω → EuclideanSpace ℝ ι}
    {g : Ω → EuclideanSpace ℝ ι × (Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hx : Measurable x) (hg : Measurable g) :
    Measurable (fun ω => dirApproxFirstProbe
      (Tests.runCovariance (Oracle.normalizedField score) u a (x ω) (g ω).1 Jc (g ω).2)) := by
  by_cases hJc : 0 < Jc
  · simp only [dirApproxFirstProbe_eq_coarseEstimate _ u a _ _ Jc _ hJc]
    have hg0 : Measurable (fun ω => (g ω).1) := measurable_fst.comp hg
    have hg1 : Measurable (fun ω => ((g ω).2 ⟨0, hJc⟩).1) :=
      measurable_fst.comp ((measurable_pi_apply (⟨0, hJc⟩ : Fin Jc)).comp (measurable_snd.comp hg))
    exact (Oracle.measurable_coarseEstimate (Oracle.measurable_normalizedField hscore)).comp
      ((measurable_const.prodMk measurable_const).prodMk (hx.prodMk (hg0.prodMk hg1)))
  · have : ∀ ω, dirApproxFirstProbe
        (Tests.runCovariance (Oracle.normalizedField score) u a (x ω) (g ω).1 Jc (g ω).2) = 0 := by
      intro ω
      simp [dirApproxFirstProbe, hJc]
    simp only [this]
    exact measurable_const

/-- The second moment statistic of an interpreted covariance run is measurable for a measurable cache. -/
theorem dirApproxMeasurable_momentStatistic (u a v : ℝ) (Jc : ℕ) {x cache : Ω → EuclideanSpace ℝ ι}
    {g : Ω → EuclideanSpace ℝ ι × (Fin Jc → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hx : Measurable x) (hc : Measurable cache) (hg : Measurable g) :
    Measurable (fun ω => dirApproxMomentStatistic v (cache ω)
      (Tests.runCovariance (Oracle.normalizedField score) u a (x ω) (g ω).1 Jc (g ω).2)) := by
  unfold dirApproxMomentStatistic
  have hs := approxMeasurable_covarianceStatistic score hscore u a hx hg
  have hp := dirApproxMeasurable_firstProbe score hscore u a Jc hx hg
  exact (hs.const_mul _).add (((hp.const_smul v⁻¹).sub hc).norm.pow_const 2)

/-! ### Picard rounds -/

section Rounds
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (a : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι}

/-- Every centered nodal estimate of a round is measurable. -/
theorem dirApproxMeasurable_roundData {st : Ω → CoarseStored J ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st)
    {g : Ω → Fin J → Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => dirApproxRoundData hJ s h (z ω) (m ω) a score (st ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  unfold dirApproxRoundData dirApproxGridValues dirApproxGridValue dirApproxNodePoint
  have hgo := hg (dirApproxOwner i j).1 (dirApproxOwner i j).2
  have he := approxMeasurable_estimateValue .coarse a score hscore
    (coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2)
    (measurable_coarseStoredEval hJ s h
      (coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) hz hm hst)
    (measurable_fst.comp hgo) (measurable_snd.comp hgo)
  exact he.sub (hm.const_smul (Real.exp (coarseNode hJ s h i j - s)))

/-- The estimate at a Picard slot is measurable. -/
theorem dirApproxMeasurable_slotEstimate {st : Ω → CoarseStored J ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st) (g : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hg : Measurable g) (i j : Fin J) :
    Measurable (fun ω => dirApproxGridValue .coarse a (coarseNode hJ s h)
      (dirApproxNodePoint hJ s h (z ω) (m ω) (st ω)) score (g ω) i j) := by
  unfold dirApproxGridValue dirApproxNodePoint
  exact approxMeasurable_estimateValue .coarse a score hscore (coarseNode hJ s h i j)
    (measurable_coarseStoredEval hJ s h (coarseNode hJ s h i j) hz hm hst) (measurable_fst.comp hg)
    (measurable_snd.comp hg)

/-- The nominal point `Z^{[k]}(u_{ι,j})` of a Picard slot is measurable. -/
theorem dirApproxMeasurable_slotPoint {st : Ω → CoarseStored J ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st) (i j : Fin J) :
    Measurable (fun ω => dirApproxNodePoint hJ s h (z ω) (m ω) (st ω) i j) :=
  measurable_coarseStoredEval hJ s h (coarseNode hJ s h i j) hz hm hst

variable {g : Ω → ℕ → Fin J → Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- **The stored curve after `K` rounds is measurable** in the starting point, the cache and the Gaussian
arrays. -/
theorem dirApproxMeasurable_storedRecurrence (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) :
    Measurable (fun ω => dirApproxCoarseStoredRecurrence hJ s h (z ω) (m ω) a score (g ω) K) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    exact measurable_someCoarse (dirApproxMeasurable_roundData score hscore hJ s h a hz hm ih
      (fun i j => hg K i j))

/-- The iterate `Z^{[K]}(u)` is measurable. -/
theorem dirApproxMeasurable_coarseCurve (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) (u : ℝ) :
    Measurable (fun ω => dirApproxCoarseCurve hJ s h (z ω) (m ω) a score (g ω) K u) :=
  measurable_coarseStoredEval hJ s h u hz hm
    (dirApproxMeasurable_storedRecurrence score hscore hJ s h a hz hm hg K)

end Rounds

omit hscore in
/-- The pass flag of an `untilReject` execution is measurable when every instruction's decision is, also when
the decision rule itself depends measurably on the point. -/
theorem dirApproxMeasurable_untilRejectFlag {X : Type*} (accept : Ω → X → Bool) (n : ℕ)
    (v : Fin n → Ω → X) (hv : ∀ i, Measurable (fun ω => accept ω (v i ω))) :
    Measurable (fun ω => (untilRejectValues (accept ω) n (fun i => v i ω)).1) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hset : MeasurableSet {ω | accept ω (v 0 ω) = true} :=
      (hv 0) (measurableSet_singleton true)
    have h1 := ih (fun i => v i.succ) (fun i => hv i.succ)
    have : (fun ω => (untilRejectValues (accept ω) (n + 1) (fun i => v i ω)).1) =
        fun ω => if accept ω (v 0 ω) = true then
          (untilRejectValues (accept ω) n (fun i => v i.succ ω)).1 else false := by
      funext ω
      simp only [untilRejectValues]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hset h1 measurable_const

/-! ### Auxiliary points and tests -/

section Aux
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι}

omit hscore in
theorem dirApproxMeasurable_auxQueryPoint {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d) (k : Posterior.HullIndex P.J) :
    Measurable (fun ω => dirApproxAuxQueryPoint P hJ h (z ω) (m ω) (d ω) k) := by
  unfold dirApproxAuxQueryPoint Tests.cachedEulerPoint
  exact (hz.add (hm.const_smul (_ : ℝ))).add
    ((measurable_coarseCoefficient hJ hd k.1.1 k.1.2).const_smul (_ : ℝ))

/-- The decision of the second moment test at one auxiliary point is measurable. -/
theorem dirApproxMeasurable_auxAccept {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hgc : Measurable gc) (k : Posterior.HullIndex P.J) :
    Measurable (fun ω => dirApproxAuxAccept P h (m ω)
      (dirApproxAuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score (gc ω) k)) := by
  have hx := dirApproxMeasurable_auxQueryPoint P hJ h hz hm hd k
  have hmom := dirApproxMeasurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hx hm hgc
  exact approxMeasurable_accepts hmom P.κmom P.L

/-- The pass flag of a whole auxiliary block is measurable. -/
theorem dirApproxMeasurable_auxBlockFlag {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → Posterior.HullIndex P.J →
      EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hgc : ∀ p, Measurable (fun ω => gc ω p)) :
    Measurable (fun ω => (dirApproxAuxBlockPotential P hJ s h (z ω) (m ω) (d ω) score (gc ω)).1) := by
  unfold dirApproxAuxBlockPotential
  exact dirApproxMeasurable_untilRejectFlag (fun ω => dirApproxAuxAccept P h (m ω)) (2 * P.J ^ 2)
    (fun l ω => dirApproxAuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score
      (gc ω ((coarseAuxOrdinal P.J).symm l)) ((coarseAuxOrdinal P.J).symm l))
    (fun l => dirApproxMeasurable_auxAccept score hscore P hJ s h hz hm hd (hgc _) _)

end Aux

/-! ### The loop -/

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {sd : Ω → DirApproxCoarseSeeds P ι}

/-- **The pass flag and the stored curve of the loop are measurable** in the starting point, the cache and all
draws, for every measurable stored curve before the first round. -/
theorem dirApproxMeasurable_loop (hz : Measurable z) (hm : Measurable m)
    (hr : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j))
    (hac : ∀ k p, Measurable (fun ω => (sd ω).auxCov k p)) (n : ℕ) :
    ∀ (k₀ : ℕ) (previous : Ω → CoarseStored P.J ι), Measurable previous →
      Measurable (fun ω => (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
        (previous ω)).1) ∧
      Measurable (fun ω => (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
        (previous ω)).2.1) := by
  induction n with
  | zero =>
    intro k₀ previous hp
    exact ⟨measurable_const, hp⟩
  | succ n ih =>
    intro k₀ previous hp
    have hd : Measurable (fun ω => dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω)
        ((sd ω).rounds k₀)) :=
      dirApproxMeasurable_roundData score hscore hJ s h P.a hz hm hp
        (g := fun ω => (sd ω).rounds k₀) (fun i j => hr k₀ i j)
    have hflag := dirApproxMeasurable_auxBlockFlag score hscore P hJ s h hz hm hd
      (gc := fun ω => (sd ω).auxCov k₀) (fun p => hac k₀ p)
    have hset : MeasurableSet {ω | (dirApproxAuxBlockPotential P hJ s h (z ω) (m ω)
        (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
        ((sd ω).auxCov k₀)).1 = true} := hflag (measurableSet_singleton true)
    have ht := ih (k₀ + 1) (fun ω => some (dirApproxRoundData hJ s h (z ω) (m ω) P.a score
      (previous ω) ((sd ω).rounds k₀))) (measurable_someCoarse hd)
    refine ⟨?_, ?_⟩
    · have e : (fun ω => (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).1) = fun ω =>
          if (dirApproxAuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxCov k₀)).1 = true then
            (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).1
          else false := by
        funext ω
        simp only [dirApproxLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.1 measurable_const
    · have e : (fun ω => (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).2.1) = fun ω =>
          if (dirApproxAuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxCov k₀)).1 = true then
            (dirApproxLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).2.1
          else some (dirApproxRoundData hJ s h (z ω) (m ω) P.a score (previous ω)
            ((sd ω).rounds k₀)) := by
        funext ω
        simp only [dirApproxLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.2 (measurable_someCoarse hd)

end Loop

/-! ### Residual validation -/

section Residual
variable {J : ℕ} (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {st : Ω → CoarseStored J ι}

omit hscore in
/-- The one-sided derivative of the computed candidate is measurable. -/
theorem dirApproxMeasurable_candidateDerivative (hm : Measurable m) (hst : Measurable st)
    (i : Fin J) (u : ℝ) :
    Measurable (fun ω => dirApproxCandidateDerivative hJ s h (m ω) (st ω) i u) := by
  have hs : Measurable (fun d : CoarseArray J ι => lobattoInterpolate hJ
      (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ) (d i) u) := by
    unfold lobattoInterpolate vectorInterpolate
    exact Finset.measurable_sum _ fun j _ =>
      ((@measurable_pi_apply (Fin J) (fun _ => E) _ j).comp
        (@measurable_pi_apply (Fin J) (fun _ => Fin J → E) _ i)).const_smul
        ((Lagrange.basis Finset.univ (lobattoNode J hJ (directCoarseEndpoint J s h i.castSucc)
          (directCoarseEndpoint J s h i.succ)) j).eval u)
  have hsum := hs.sumElim (measurable_const : Measurable (fun _ : PUnit => (0 : E)))
  have he := hsum.comp ((coarseStoredMeasurableEquiv J).measurable.comp hst)
  unfold dirApproxCandidateDerivative
  refine (hm.const_smul (Real.exp (u - s))).add ?_
  convert he using 1
  funext ω
  dsimp only [Function.comp_def]
  cases st ω <;> rfl

/-- **The residual statistic of the interpreted validation is measurable** in the starting point, the cache,
the stored candidate and the validation draws. -/
theorem dirApproxMeasurable_residualStatistic (a : ℝ) (hz : Measurable z) (hm : Measurable m)
    (hst : Measurable st)
    {g : Ω → Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => (dirApproxResidualPotentialRecord hJ hNv s h (z ω) (m ω) (st ω) a score
      (g ω)).statistic) := by
  unfold dirApproxResidualPotentialRecord
  refine approxMeasurable_residualStatistic
    (dZ := fun ω => dirApproxValDerivative hJ hNv s h (m ω) (st ω))
    (mhat := fun ω => dirApproxGridValues .coarse a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h (z ω) (m ω) (st ω)) score (g ω)) ?_ ?_
  · intro i j
    exact dirApproxMeasurable_candidateDerivative hJ s h hm hst i _
  · intro i j
    unfold dirApproxGridValues dirApproxGridValue dirApproxValPoint
    have hgo := hg (dirApproxOwner i j).1 (dirApproxOwner i j).2
    exact approxMeasurable_estimateValue .coarse a score hscore
      (dirApproxValNode hNv s h (dirApproxOwner i j).1 (dirApproxOwner i j).2)
      (measurable_coarseStoredEval hJ s h
        (dirApproxValNode hNv s h (dirApproxOwner i j).1 (dirApproxOwner i j).2) hz hm hst)
      (measurable_fst.comp hgo) (measurable_snd.comp hgo)

/-- The estimate at a validation node is measurable. -/
theorem dirApproxMeasurable_validationEstimate (a : ℝ) (hz : Measurable z) (hm : Measurable m)
    (hst : Measurable st) (g : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hg : Measurable g)
    (i : Fin J) (j : Fin (Nv + 1)) :
    Measurable (fun ω => dirApproxGridValue .coarse a (dirApproxValNode hNv s h)
      (dirApproxValPoint hJ hNv s h (z ω) (m ω) (st ω)) score (g ω) i j) := by
  unfold dirApproxGridValue dirApproxValPoint
  exact approxMeasurable_estimateValue .coarse a score hscore (dirApproxValNode hNv s h i j)
    (measurable_coarseStoredEval hJ s h (dirApproxValNode hNv s h i j) hz hm hst)
    (measurable_fst.comp hg) (measurable_snd.comp hg)

end Residual

/-! ### The coarse step -/

section Step
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  {z : Ω → EuclideanSpace ℝ ι} {sd : Ω → DirApproxCoarseSeeds P ι}

/-- The cache of the step (the first positive probe of the starting test) is measurable. -/
theorem dirApproxMeasurable_cache (hz : Measurable z) (hsd : DirApproxSeedsMeasurable P sd) :
    Measurable (fun ω => dirApproxFirstProbe
      (approxCovarianceRecordOf score s P.a (z ω) P.Jcov (sd ω).startCov).run) :=
  dirApproxMeasurable_firstProbe score hscore s P.a P.Jcov hz hsd.startCov

/-- The nominal point of the Euler look-ahead test, `Z^E(u₊)` with the cache, is measurable. -/
theorem dirApproxMeasurable_eulerNominal (hz : Measurable z) (hsd : DirApproxSeedsMeasurable P sd) :
    Measurable (fun ω => Tests.cachedEulerPoint (z ω) (dirApproxFirstProbe
      (approxCovarianceRecordOf score s P.a (z ω) P.Jcov (sd ω).startCov).run) (Real.exp (3 * h))) :=
  approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) hz
    (dirApproxMeasurable_cache score hscore P s hz hsd)

/-- **The decision of the coarse local step is measurable** in the starting point and in every Gaussian
draw. -/
theorem dirApproxMeasurable_coarse_accepted (hz : Measurable z) (hsd : DirApproxSeedsMeasurable P sd) :
    Measurable (fun ω => (dirApproxCoarsePotential P hJ hNv s h (z ω) (sd ω) score).accepted) := by
  have hc := dirApproxMeasurable_cache score hscore P s hz hsd
  have hzE := dirApproxMeasurable_eulerNominal score hscore P s h hz hsd
  have hloop := dirApproxMeasurable_loop score hscore P hJ s h (z := z)
    (m := fun ω => dirApproxFirstProbe
      (approxCovarianceRecordOf score s P.a (z ω) P.Jcov (sd ω).startCov).run) (sd := sd)
    hz hc hsd.rounds hsd.auxCov P.K 0 (fun _ => none) measurable_const
  have hres := dirApproxMeasurable_residualStatistic score hscore hJ hNv s h P.a hz hc hloop.2
    (g := fun ω => (sd ω).residual) hsd.residual
  have h0 := approxMeasurable_covarianceStatistic score hscore (J := P.Jcov) s P.a hz hsd.startCov
  have h1 := dirApproxMeasurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hzE hc hsd.eulerCov
  have hmix : Measurable (fun ω => (approxMixedRecordOf score s (z ω)
      (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a (z ω) P.Jcov
        (sd ω).startCov).run) (Real.exp (3 * h)) P.a (sd ω).mixed).statistic) :=
    approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h)) P.a hz hc hsd.mixed
  have hflag := hloop.1
  rw [show (fun ω => (dirApproxCoarsePotential P hJ hNv s h (z ω) (sd ω) score).accepted) = _ from
    funext fun ω => dirApproxCoarsePotential_accepted_eq P hJ hNv s h (z ω) (sd ω) score]
  have hs (S : Ω → ℝ) (hS : Measurable S) (κ ℓ : ℝ) :
      MeasurableSet {ω | approxAccepts (S ω) κ ℓ = true} :=
    (approxMeasurable_accepts hS κ ℓ) (measurableSet_singleton true)
  refine Measurable.ite (hs _ h0 _ _) (Measurable.ite (hs _ h1 _ _)
    (Measurable.ite (hs _ hmix _ _) ?_ measurable_const) measurable_const) measurable_const
  exact Measurable.ite (hflag (measurableSet_singleton true))
    (approxMeasurable_accepts hres P.κres P.ε) measurable_const

/-- **The stored predictor returned by the coarse step is measurable**: it is the curve of the loop if every
prefix test accepted, and the Euler tag otherwise. -/
theorem dirApproxMeasurable_coarse_stored (hz : Measurable z) (hsd : DirApproxSeedsMeasurable P sd) :
    Measurable (fun ω => (dirApproxCoarsePotential P hJ hNv s h (z ω) (sd ω) score).stored) := by
  have hc := dirApproxMeasurable_cache score hscore P s hz hsd
  have hzE := dirApproxMeasurable_eulerNominal score hscore P s h hz hsd
  have hloop := dirApproxMeasurable_loop score hscore P hJ s h (z := z)
    (m := fun ω => dirApproxFirstProbe
      (approxCovarianceRecordOf score s P.a (z ω) P.Jcov (sd ω).startCov).run) (sd := sd)
    hz hc hsd.rounds hsd.auxCov P.K 0 (fun _ => none) measurable_const
  have h0 := approxMeasurable_covarianceStatistic score hscore (J := P.Jcov) s P.a hz hsd.startCov
  have h1 := dirApproxMeasurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hzE hc hsd.eulerCov
  have hmix : Measurable (fun ω => (approxMixedRecordOf score s (z ω)
      (dirApproxFirstProbe (approxCovarianceRecordOf score s P.a (z ω) P.Jcov
        (sd ω).startCov).run) (Real.exp (3 * h)) P.a (sd ω).mixed).statistic) :=
    approxMeasurable_mixedStatistic score hscore s (Real.exp (3 * h)) P.a hz hc hsd.mixed
  rw [show (fun ω => (dirApproxCoarsePotential P hJ hNv s h (z ω) (sd ω) score).stored) = _ from
    funext fun ω => dirApproxCoarsePotential_stored_eq P hJ hNv s h (z ω) (sd ω) score]
  have hs (S : Ω → ℝ) (hS : Measurable S) (κ ℓ : ℝ) :
      MeasurableSet {ω | approxAccepts (S ω) κ ℓ = true} :=
    (approxMeasurable_accepts hS κ ℓ) (measurableSet_singleton true)
  exact Measurable.ite (hs _ h0 _ _) (Measurable.ite (hs _ h1 _ _)
    (Measurable.ite (hs _ hmix _ _) hloop.2 measurable_const) measurable_const) measurable_const

end Step

/-! ### The fine step -/

section Fine
variable {J : ℕ} (hJ : 2 ≤ J) (s h a : ℝ) {z m : Ω → EuclideanSpace ℝ ι}

omit hscore in
/-- Reading a stored fine curve at a time is measurable in the stored data, the starting point and the cache. -/
theorem dirApproxMeasurable_fineStoredEval {st : Ω → FineStored J ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st) (u : ℝ) :
    Measurable (fun ω => fineStoredEval hJ s h (z ω) (m ω) (st ω) u) := by
  unfold fineStoredEval
  have hs : Measurable (fun v : Fin J → E => directFineNodalIntegral hJ s h v u) := by
    unfold directFineNodalIntegral integratedLobatto
    exact Finset.measurable_sum _ fun j' _ => (@measurable_pi_apply (Fin J) (fun _ => E) _ j').const_smul (_ : ℝ)
  have hsum := hs.sumElim (measurable_const : Measurable (fun _ : PUnit => (0 : E)))
  have hequiv : Measurable (Equiv.optionEquivSumPUnit.{0, u} (Fin J → E)) :=
    Measurable.of_comap_le le_rfl
  have he := hsum.comp (hequiv.comp hst)
  have hc : Measurable (fun ω => match st ω with
      | none => (0 : E)
      | some values => directFineNodalIntegral hJ s h values u) := by
    convert he using 1
    funext ω
    dsimp only [Function.comp_def]
    cases st ω <;> rfl
  exact (hz.add (hm.const_smul (Real.exp (u - s) - 1))).add hc

/-- The centered estimate at a fresh node of a round of the fine step is measurable. -/
theorem dirApproxMeasurable_fineSlotValue {st : Ω → FineStored J ι}
    {g : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hz : Measurable z) (hm : Measurable m)
    (hst : Measurable st) (hg : Measurable g) (j : Fin (J - 1)) :
    Measurable (fun ω => dirApproxFineSlotValue hJ s h (z ω) (m ω) a score (st ω) (g ω) j) := by
  unfold dirApproxFineSlotValue
  have he := approxMeasurable_estimateValue .fine a score hscore (fineNode hJ s h j)
    (dirApproxMeasurable_fineStoredEval hJ s h hz hm hst (fineNode hJ s h j))
    (measurable_fst.comp hg) (measurable_snd.comp hg)
  exact he.sub (hm.const_smul (Real.exp (fineNode hJ s h j - s)))

variable {g : Ω → ℕ → Fin (J - 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- **The stored curve of the fine step after `K` rounds is measurable.** -/
theorem dirApproxMeasurable_fineStoredRecurrence (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k j, Measurable (fun ω => g ω k j)) (K : ℕ) :
    Measurable (fun ω => dirApproxFineStoredRecurrence hJ s h (z ω) (m ω) a score (g ω) K) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    refine measurable_someFine (Measurable.of_eval fun j => ?_)
    unfold fillFineNodes
    by_cases hj : j.val = 0
    · simp only [hj, dite_true]
      exact measurable_const
    · simp only [hj, dite_false]
      exact dirApproxMeasurable_fineSlotValue score hscore hJ s h a hz hm ih (hg K _) _

/-- The cache and the stored curve returned by the fine step are measurable in the starting point and the
draws. -/
theorem dirApproxMeasurable_fine_result {gc : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hz : Measurable z) (hgc : Measurable gc) (hg : ∀ k j, Measurable (fun ω => g ω k j)) (K : ℕ) :
    Measurable (fun ω =>
      ((run score (dirApproxFineProgram hJ s h (z ω) a (gc ω) (g ω) K)).1.1.value,
        (run score (dirApproxFineProgram hJ s h (z ω) a (gc ω) (g ω) K)).1.2)) := by
  have hc : Measurable (fun ω => (dirApproxFineCacheRun s (z ω) a score (gc ω)).value) :=
    approxMeasurable_estimateValue .fine a score hscore s hz (measurable_fst.comp hgc)
      (measurable_snd.comp hgc)
  simp only [run_dirApproxFineProgram]
  exact hc.prodMk (dirApproxMeasurable_fineStoredRecurrence score hscore hJ s h a hz hc hg K)

end Fine

end SqrtDiffusion.Algorithm.Execution
