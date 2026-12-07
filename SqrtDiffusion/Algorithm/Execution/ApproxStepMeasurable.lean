import SqrtDiffusion.Algorithm.Execution.ApproxMeasurable
import SqrtDiffusion.Tests.MixedTimeDecisionAssembly

/-! # Measurability of the test statistics and decisions of the coarse local step

For a jointly measurable score and measurable starting point and draws, every statistic of the
coarse step (the covariance statistics, the mean displacement statistic, the mixed-time statistic,
the equal-time statistics and the residual statistic) is measurable, hence so is every acceptance
set `{S ≤ κ ℓ}`; the Boolean pass flags of the auxiliary blocks and of the loop, and the stored
curve at the end of the loop, are measurable.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

include hscore

/-- The statistic of the interpreted covariance test is measurable in the nominal point and
draws. -/
theorem approxMeasurable_covarianceStatistic (u a : ℝ) {x : Ω → EuclideanSpace ℝ ι}
    {g : Ω → EuclideanSpace ℝ ι × (Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hx : Measurable x) (hg : Measurable g) :
    Measurable (fun ω => (Tests.runCovariance (Oracle.normalizedField score) u a (x ω) (g ω).1 J
      (g ω).2).statistic) := by
  have h := Tests.measurable_runCovariance_statistic (Oracle.normalizedField score)
    (Oracle.measurable_normalizedField hscore) u a (H := Ω) x (fun _ => 0) hx measurable_const J
  have hq : Measurable (fun ω : Ω => ((ω, (g ω).1), (g ω).2)) :=
    (measurable_id.prodMk (measurable_fst.comp hg)).prodMk (measurable_snd.comp hg)
  simpa only [add_zero, Function.comp_def] using h.comp hq

/-- The mixed-time statistic is measurable. -/
theorem approxMeasurable_mixedStatistic (s v a : ℝ) {z cache : Ω → EuclideanSpace ℝ ι}
    {g : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g) :
    Measurable (fun ω => Tests.approximateMixedTimeStatistic (Oracle.normalizedField score) s
      (z ω) (cache ω) v a (g ω)) := by
  have hf := Oracle.measurable_normalizedField hscore
  have hfld (w : ℝ) : Measurable (Oracle.normalizedField score w) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have h2 := Tests.measurable_historyApproximateComponent (H := Ω)
    (Oracle.normalizedField score) s v a z cache (fun ω => (g ω).2) hz hc
    (measurable_snd.comp hg) (hfld _)
  have h1 := Tests.measurable_historyApproximateComponent (H := Ω)
    (Oracle.normalizedField score) s 1 a z cache (fun ω => (g ω).1) hz hc
    (measurable_fst.comp hg) (hfld _)
  unfold Tests.approximateMixedTimeStatistic
  exact (h2.sub h1).const_mul _

/-- The Euler look-ahead point is measurable in the starting point and the cache. -/
theorem approxMeasurable_eulerPoint (v : ℝ) {z cache : Ω → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hc : Measurable cache) :
    Measurable (fun ω => Tests.cachedEulerPoint (z ω) (cache ω) v) := by
  unfold Tests.cachedEulerPoint
  exact hz.add (hc.const_smul (v - 1))

omit hscore in
/-- The pass flag of an `untilReject` execution is measurable when every instruction's decision
is. -/
theorem approxMeasurable_untilRejectFlag {X : Type*} (accept : X → Bool) (n : ℕ)
    (v : Fin n → Ω → X) (hv : ∀ i, Measurable (fun ω => accept (v i ω))) :
    Measurable (fun ω => (untilRejectValues accept n (fun i => v i ω)).1) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hset : MeasurableSet {ω | accept (v 0 ω) = true} :=
      (hv 0) (measurableSet_singleton true)
    have h1 := ih (fun i => v i.succ) (fun i => hv i.succ)
    have : (fun ω => (untilRejectValues accept (n + 1) (fun i => v i ω)).1) =
        fun ω => if accept (v 0 ω) = true then
          (untilRejectValues accept n (fun i => v i.succ ω)).1 else false := by
      funext ω
      simp only [untilRejectValues]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hset h1 measurable_const

omit hscore in
/-- The decision `S ≤ κ ℓ` of a measurable statistic is measurable. -/
theorem approxMeasurable_accepts {S : Ω → ℝ} (hS : Measurable S) (κ ℓ : ℝ) :
    Measurable (fun ω => approxAccepts (S ω) κ ℓ) := by
  have hset : MeasurableSet {ω | S ω ≤ κ * ℓ} := measurableSet_le hS measurable_const
  have : (fun ω => approxAccepts (S ω) κ ℓ) = fun ω => decide (S ω ≤ κ * ℓ) := rfl
  rw [this]
  refine measurable_to_bool ?_
  have hp : (fun ω => decide (S ω ≤ κ * ℓ)) ⁻¹' {true} = {ω | S ω ≤ κ * ℓ} := by
    ext ω
    simp
  rw [hp]
  exact hset

omit hscore in
/-- The residual statistic is a finite supremum of measurable norms. -/
theorem approxMeasurable_residualStatistic {M Nv : ℕ}
    {dZ mhat : Ω → Fin M → Fin (Nv + 1) → EuclideanSpace ℝ ι}
    (hd : ∀ i j, Measurable (fun ω => dZ ω i j)) (hm : ∀ i j, Measurable (fun ω => mhat ω i j)) :
    Measurable (fun ω => approxResidualStatistic (dZ ω) (mhat ω)) := by
  unfold approxResidualStatistic
  have hh (t : Finset (Fin M × Fin (Nv + 1))) : Measurable (fun ω =>
      (t.sup fun p : Fin M × Fin (Nv + 1) => ‖dZ ω p.1 p.2 - mhat ω p.1 p.2‖₊ : NNReal)) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.sup_empty] using
        (measurable_const : Measurable (fun _ : Ω => (⊥ : NNReal)))
    | @insert p t hp ih =>
      simp only [Finset.sup_insert]
      exact (((hd p.1 p.2).sub (hm p.1 p.2)).nnnorm).max ih
  exact (hh Finset.univ).coe_nnreal_real

/-! ### Auxiliary tests -/

section Aux

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (s h : ℝ) (mesh : Fin (M + 1) → ℝ)

omit hscore in
theorem approxMeasurable_auxPointOf {d : Ω → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι}
    {zE : Ω → EuclideanSpace ℝ ι} (hd : Measurable d) (hzE : Measurable zE)
    (p : ApproxAuxIndex M N) :
    Measurable (fun ω => approxAuxPoint hN P s h mesh (d ω) (zE ω) p) := by
  unfold approxAuxPoint retainedAuxPoint retainedScaledCoefficient
  exact hzE.add ((((approxMeasurable_coefficient hN s mesh p.1 p.2.1).comp hd).const_smul
    (_ : ℝ)).const_smul (_ : ℝ))

/-- The decision of the pair of tests at one auxiliary point is measurable. -/
theorem approxMeasurable_auxAccept {d : Ω → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι}
    {zE : Ω → EuclideanSpace ℝ ι} {eE : Ω → ApproxEstimateRecord ι}
    {gc : Ω → EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {ge : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hd : Measurable d) (hzE : Measurable zE) (heE : Measurable (fun ω => (eE ω).run.value))
    (hgc : Measurable gc) (hge : Measurable ge) (p : ApproxAuxIndex M N) :
    Measurable (fun ω => approxAuxAccept P (approxAuxPotentialRecord hN P s h mesh score (zE ω)
      (eE ω) (d ω) (gc ω) (ge ω) p)) := by
  have hx := approxMeasurable_auxPointOf hN P s h mesh hd hzE p
  have hcov := approxMeasurable_covarianceStatistic score hscore (s + 3 * h) P.a hx hgc
  have hest := approxMeasurable_estimateValue .coarse P.a score hscore (s + 3 * h) hx
    (measurable_fst.comp hge) (measurable_snd.comp hge)
  have heq : Measurable (fun ω => Tests.equalTimeEstimateStatistic
      (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (zE ω)
      (Oracle.runEstimate .coarse (Oracle.normalizedField score) (s + 3 * h) P.a
        (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (ge ω).1 (ge ω).2).value
      (eE ω).run.value) := by
    unfold Tests.equalTimeEstimateStatistic
    exact (hx.sub hzE).inner (hest.sub heE)
  have key : ∀ ω, approxAuxAccept P (approxAuxPotentialRecord hN P s h mesh score (zE ω)
      (eE ω) (d ω) (gc ω) (ge ω) p) =
      if approxAccepts (Tests.runCovariance (Oracle.normalizedField score) (s + 3 * h) P.a
          (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (gc ω).1 P.Jcov (gc ω).2).statistic
          P.κcov P.L = true then
        approxAccepts (Tests.equalTimeEstimateStatistic
          (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (zE ω)
          (Oracle.runEstimate .coarse (Oracle.normalizedField score) (s + 3 * h) P.a
            (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (ge ω).1 (ge ω).2).value
          (eE ω).run.value) P.κeq P.ℓeq
      else false := by
    intro ω
    unfold approxAuxPotentialRecord approxAuxAccept
    by_cases hc : approxAccepts (Tests.runCovariance (Oracle.normalizedField score) (s + 3 * h) P.a
          (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (gc ω).1 P.Jcov (gc ω).2).statistic
          P.κcov P.L = true
    · simp [approxAuxCovarianceRecord, approxAuxEstimateRecord, approxEqualTime, hc]
    · simp [approxAuxCovarianceRecord, hc]
  simp only [key]
  have hset : MeasurableSet {ω | approxAccepts (Tests.runCovariance (Oracle.normalizedField score)
      (s + 3 * h) P.a (approxAuxPoint hN P s h mesh (d ω) (zE ω) p) (gc ω).1 P.Jcov (gc ω).2).statistic
      P.κcov P.L = true} :=
    (approxMeasurable_accepts hcov P.κcov P.L) (measurableSet_singleton true)
  exact Measurable.ite hset (approxMeasurable_accepts heq P.κeq P.ℓeq) measurable_const

/-- The pass flag of a whole auxiliary block is measurable. -/
theorem approxMeasurable_auxBlockFlag {d : Ω → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι}
    {zE : Ω → EuclideanSpace ℝ ι} {eE : Ω → ApproxEstimateRecord ι}
    {gc : Ω → ApproxAuxIndex M N →
      EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {ge : Ω → ApproxAuxIndex M N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hd : Measurable d) (hzE : Measurable zE) (heE : Measurable (fun ω => (eE ω).run.value))
    (hgc : ∀ p, Measurable (fun ω => gc ω p)) (hge : ∀ p, Measurable (fun ω => ge ω p)) :
    Measurable (fun ω => (approxAuxBlockPotential hN P s h mesh score (zE ω) (eE ω) (d ω)
      (gc ω) (ge ω)).1) := by
  unfold approxAuxBlockPotential
  exact approxMeasurable_untilRejectFlag (approxAuxAccept P) (approxAuxCount M N)
    (fun l ω => approxAuxPotentialRecord hN P s h mesh score (zE ω) (eE ω) (d ω)
      (gc ω ((approxAuxOrdinal M N).symm l)) (ge ω ((approxAuxOrdinal M N).symm l))
      ((approxAuxOrdinal M N).symm l))
    (fun l => approxMeasurable_auxAccept score hscore hN P s h mesh hd hzE heE
      (hgc _) (hge _) _)

end Aux

/-! ### The loop and the residual test -/

section Loop

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (s h : ℝ) (mesh : Fin (M + 1) → ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {sd : Ω → ApproxCoarseSeeds P N M ι}
  {eE : Ω → ApproxEstimateRecord ι}

/-- **The pass flag and the stored curve of the loop are measurable** in the starting point, the
cache and all draws: for every measurable stored curve before the first round, the flag
(all `n` rounds with all their auxiliary tests accepted) and the curve after the loop are
measurable. -/
theorem approxMeasurable_loop (hz : Measurable z) (hm : Measurable m)
    (heE : Measurable (fun ω => (eE ω).run.value))
    (hr : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j))
    (hac : ∀ k p, Measurable (fun ω => (sd ω).auxCov k p))
    (hae : ∀ k p, Measurable (fun ω => (sd ω).auxEst k p)) (n : ℕ) :
    ∀ (k₀ : ℕ) (previous : Ω → ApproxStored N M ι), Measurable previous →
      Measurable (fun ω => (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω)
        n k₀ (previous ω)).1) ∧
      Measurable (fun ω => (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω)
        n k₀ (previous ω)).2.1) := by
  induction n with
  | zero =>
    intro k₀ previous hp
    exact ⟨measurable_const, hp⟩
  | succ n ih =>
    intro k₀ previous hp
    have hd : Measurable (fun ω => approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score
        (previous ω) ((sd ω).rounds k₀)) :=
      approxMeasurable_roundData hN s mesh .coarse P.a score hscore hz hm hp
        (g := fun ω => (sd ω).rounds k₀) (fun i j => hr k₀ i j)
    have hzE := approxMeasurable_eulerPoint score hscore (Real.exp (3 * h)) hz hm
    have hflag := approxMeasurable_auxBlockFlag score hscore hN P s h mesh hd hzE heE
      (gc := fun ω => (sd ω).auxCov k₀) (ge := fun ω => (sd ω).auxEst k₀)
      (fun p => hac k₀ p) (fun p => hae k₀ p)
    have hset : MeasurableSet {ω | (approxAuxBlockPotential hN P s h mesh score
        (Tests.cachedEulerPoint (z ω) (m ω) (Real.exp (3 * h))) (eE ω)
        (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω) ((sd ω).rounds k₀))
        ((sd ω).auxCov k₀) ((sd ω).auxEst k₀)).1 = true} :=
      hflag (measurableSet_singleton true)
    have ht := ih (k₀ + 1) (fun ω => some (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score
      (previous ω) ((sd ω).rounds k₀))) (approxMeasurable_some hd)
    refine ⟨?_, ?_⟩
    · have e : (fun ω => (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω)
          (n + 1) k₀ (previous ω)).1) = fun ω =>
          if (approxAuxBlockPotential hN P s h mesh score
            (Tests.cachedEulerPoint (z ω) (m ω) (Real.exp (3 * h))) (eE ω)
            (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω)
              ((sd ω).rounds k₀)) ((sd ω).auxCov k₀) ((sd ω).auxEst k₀)).1 = true then
            (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω) n (k₀ + 1)
              (some (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω)
                ((sd ω).rounds k₀)))).1
          else false := by
        funext ω
        simp only [approxLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.1 measurable_const
    · have e : (fun ω => (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω)
          (n + 1) k₀ (previous ω)).2.1) = fun ω =>
          if (approxAuxBlockPotential hN P s h mesh score
            (Tests.cachedEulerPoint (z ω) (m ω) (Real.exp (3 * h))) (eE ω)
            (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω)
              ((sd ω).rounds k₀)) ((sd ω).auxCov k₀) ((sd ω).auxEst k₀)).1 = true then
            (approxLoopPotential hN P s h mesh score (z ω) (m ω) (sd ω) (eE ω) n (k₀ + 1)
              (some (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω)
                ((sd ω).rounds k₀)))).2.1
          else some (approxRoundData hN s mesh (z ω) (m ω) .coarse P.a score (previous ω)
            ((sd ω).rounds k₀)) := by
        funext ω
        simp only [approxLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.2 (approxMeasurable_some hd)

end Loop

section Residual

variable {N M : ℕ} (hN : 0 < N) {Nv : ℕ} (hNv : 0 < Nv) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {st : Ω → ApproxStored N M ι}

omit hscore in
/-- The one-sided derivative of the computed candidate is measurable. -/
theorem approxMeasurable_candidateDerivative (hm : Measurable m) (hst : Measurable st)
    (i : Fin M) (u : ℝ) :
    Measurable (fun ω => approxCandidateDerivative hN s mesh (m ω) (st ω) i u) := by
  have hequiv : Measurable
      (Equiv.optionEquivSumPUnit.{0, u} (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)) :=
    Measurable.of_comap_le le_rfl
  have hder : Measurable (fun st : ApproxStored N M ι =>
      (match st with
       | none => (0 : EuclideanSpace ℝ ι)
       | some d => retainedPieceDeriv hN s mesh d i u)) := by
    have hsum : Measurable (Sum.elim
        (fun d : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι => retainedPieceDeriv hN s mesh d i u)
        (fun _ : PUnit => (0 : EuclideanSpace ℝ ι))) :=
      Measurable.sumElim (approxMeasurable_pieceDeriv hN s mesh i u) measurable_const
    have : (fun st : ApproxStored N M ι =>
        (match st with
         | none => (0 : EuclideanSpace ℝ ι)
         | some d => retainedPieceDeriv hN s mesh d i u)) =
        Sum.elim (fun d : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι =>
          retainedPieceDeriv hN s mesh d i u) (fun _ : PUnit => (0 : EuclideanSpace ℝ ι)) ∘
          (Equiv.optionEquivSumPUnit.{0, u} (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)) := by
      funext st
      cases st <;> rfl
    rw [this]
    exact hsum.comp hequiv
  unfold approxCandidateDerivative
  exact (hm.const_smul (Real.exp (u - s))).add (hder.comp hst)

/-- **The residual statistic of the interpreted validation is measurable** in the starting point,
the cache, the stored candidate and the validation draws. -/
theorem approxMeasurable_residualStatistic' (a : ℝ) (hz : Measurable z) (hm : Measurable m)
    (hst : Measurable st)
    {g : Ω → Fin M → Fin (Nv + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => (approxResidualPotentialRecord hN hNv s mesh (z ω) (m ω) (st ω) score a
      (g ω)).statistic) := by
  unfold approxResidualPotentialRecord
  refine approxMeasurable_residualStatistic
    (dZ := fun ω i j => approxCandidateDerivative hN s mesh (m ω) (st ω) i
      (retainedNode hNv mesh i j))
    (mhat := fun ω => approxValidationEstimates hN hNv s mesh (z ω) (m ω) (st ω) score a (g ω))
    ?_ ?_
  · intro i j
    exact approxMeasurable_candidateDerivative hN s mesh hm hst i _
  · intro i j
    unfold approxValidationEstimates approxValidationValue
    have hgo := hg (approxOwner i j).1 (approxOwner i j).2
    exact approxMeasurable_estimateValue .coarse a score hscore
      (retainedNode hNv mesh (approxOwner i j).1 (approxOwner i j).2)
      (approxMeasurable_storedEval hN s mesh hz hm hst
        (retainedNode hNv mesh (approxOwner i j).1 (approxOwner i j).2))
      (measurable_fst.comp hgo) (measurable_snd.comp hgo)

end Residual

end SqrtDiffusion.Algorithm.Execution
