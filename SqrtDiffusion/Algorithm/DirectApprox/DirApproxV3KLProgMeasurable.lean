import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgActual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgMeasurable

/-! # `main_upper_v3` with the forward KL stage: measurability of the decisions

For a jointly measurable score, every decision of the virtual chain of the coarse step with the forward KL stage is measurable on
`E × flat seeds`: the cache `m̂_s(z)`, the starting test, the second moment tests at the Euler points, the forward KL test (the
median of the replicas of `eq:forward-kl-statistic`; the median is measurable by its counting characterization), the auxiliary
tests and the residual test.  The decision of the step and the reach of every slot follow.  Measurability of the raw trace is not
proved.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor MeasureTheory
open SqrtDiffusion.Algorithm.RetainedAssembly
open scoped RealInnerProductSpace
universe u
variable {ι : Type u} [Fintype ι]

/-! ### The median is measurable -/

theorem dirApproxV3KLMeasurable_median (n : ℕ) :
    Measurable (fun a : Fin n → ℝ => Tests.approxKLMedian a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun a : Fin 0 → ℝ => Tests.approxKLMedian a) = fun _ => 0 := by
      funext a; simp [Tests.approxKLMedian]
    rw [this]; exact measurable_const
  · refine measurable_of_Iic fun t => ?_
    have hset : (fun a : Fin n → ℝ => Tests.approxKLMedian a) ⁻¹' Set.Iic t =
        {a : Fin n → ℝ | (n - 1) / 2 < Tests.approxKLCountLE a t} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      constructor
      · intro hm
        have h1 := Tests.approxKLCountLE_median a hn
        have h2 : Tests.approxKLCountLE a (Tests.approxKLMedian a) ≤ Tests.approxKLCountLE a t := by
          unfold Tests.approxKLCountLE
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.trans hm
        omega
      · exact Tests.approxKLMedian_le_of_count a hn t
    rw [hset]
    have hcount : Measurable (fun a : Fin n → ℝ => Tests.approxKLCountLE a t) := by
      have : (fun a : Fin n → ℝ => Tests.approxKLCountLE a t) =
          fun a => ∑ i : Fin n, if a i ≤ t then 1 else 0 := by
        funext a
        unfold Tests.approxKLCountLE
        rw [Finset.card_filter]
      rw [this]
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const
        measurable_const
    exact measurableSet_lt measurable_const hcount

/-! ### The forward KL statistic is measurable -/

section KLStat
variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

include hscore

/-- **The forward KL statistic `Ŝ_KL` of the score field is measurable** in the starting point, the cache and the directions. -/
theorem dirApproxV3KLMeasurable_fieldStatistic (s vp ah : ℝ) (J Jc : ℕ) {z cache : Ω → EuclideanSpace ℝ ι}
    {G : Ω → Fin Jc → Fin (J + 2) → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hc : Measurable cache) (hG : ∀ i j, Measurable (fun ω => G ω i j)) :
    Measurable (fun ω => Tests.approxKLFieldStatistic (Oracle.normalizedField score) s vp ah J Jc (z ω)
      (cache ω) (G ω)) := by
  unfold Tests.approxKLFieldStatistic
  have hmed := dirApproxV3KLMeasurable_median Jc
  refine hmed.comp (measurable_pi_iff.mpr fun i => ?_)
  unfold Tests.approxKLFieldReplica Tests.approxKLReplica Tests.approxKLNodeComponent Tests.approxKLComponent
    Tests.approxKLZeta
  have hsm : ∀ (c : ℝ) {f : Ω → EuclideanSpace ℝ ι}, Measurable f → Measurable (fun ω => c • f ω) :=
    fun c f hf => hf.const_smul c
  have hpt (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLPoint vp J (z ω) (cache ω) j) := by
    unfold Tests.approxKLPoint
    exact hz.add (hsm (Tests.approxKLScale vp J j - 1) hc)
  have hpr (j : Fin (J + 2)) (sg : ℝ) : Measurable (fun ω => Tests.approxKLProbe (Oracle.normalizedField score)
      s vp ah J (z ω) (cache ω) j (sg • G ω i j)) := by
    unfold Tests.approxKLProbe
    exact dirApproxV3Measurable_forwardEstimate score hscore _ ah (hpt j)
      (hsm (Tests.approxKLScale vp J j) hc) (hsm sg (hG i j))
  have hpr' (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLProbe (Oracle.normalizedField score)
      s vp ah J (z ω) (cache ω) j (-(G ω i j))) := by
    have := hpr j (-1)
    simpa using this
  have hpr1 (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLProbe (Oracle.normalizedField score)
      s vp ah J (z ω) (cache ω) j (G ω i j)) := by
    have := hpr j 1
    simpa using this
  have hnode (j : Fin (J + 2)) : Measurable (fun ω =>
      ⟪(z ω - cache ω), (1 / 2 : ℝ) • ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        (Oracle.normalizedField score) s vp ah J (z ω) (cache ω) j (G ω i j) - cache ω +
        ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe (Oracle.normalizedField score) s vp ah J
          (z ω) (cache ω) j (-(G ω i j)) - cache ω))⟫ -
      Tests.approxKLScale vp J j / (2 * Real.sqrt (Tests.approxKLPrecision vp ah J j)) *
        ⟪G ω i j, ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe (Oracle.normalizedField score) s vp ah J
          (z ω) (cache ω) j (G ω i j) - cache ω) -
          ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe (Oracle.normalizedField score) s vp ah J
          (z ω) (cache ω) j (-(G ω i j)) - cache ω)⟫) := by
    have a1 : Measurable (fun ω => (Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        (Oracle.normalizedField score) s vp ah J (z ω) (cache ω) j (G ω i j) - cache ω) :=
      (hsm _ (hpr1 j)).sub hc
    have a2 : Measurable (fun ω => (Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        (Oracle.normalizedField score) s vp ah J (z ω) (cache ω) j (-(G ω i j)) - cache ω) :=
      (hsm _ (hpr' j)).sub hc
    exact ((hz.sub hc).inner (hsm (1 / 2 : ℝ) (a1.add a2))).sub
      (Measurable.const_mul ((hG i j).inner (a1.sub a2)) _)
  exact (measurable_const.mul ((Finset.measurable_sum _ fun j _ => (hnode j).const_mul _).sub (hnode 0)))

end KLStat

/-! ### Antithetic covariance runs, the auxiliary tests and the Picard loop -/

section AuxLoop
variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

include hscore

theorem dirApproxV3KLMeasurable_pairs {Jc : ℕ} {G : Ω → Fin Jc → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (fun ω => dirApproxV3KLPairOf (G ω)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hG).prodMk ((measurable_pi_apply i).comp hG).neg

/-- The statistic `Ŝ_cov` of an antithetic cache-centred run is measurable. -/
theorem dirApproxV3KLMeasurable_covStatistic (u a : ℝ) (Jc : ℕ) {x c : Ω → EuclideanSpace ℝ ι}
    {G : Ω → Fin Jc → EuclideanSpace ℝ ι} (hx : Measurable x) (hc : Measurable c) (hG : Measurable G) :
    Measurable (fun ω => (Tests.runCovarianceAntithetic (Oracle.normalizedField score) u a (x ω) (c ω) Jc
      (G ω)).statistic) :=
  (dirApproxV3Measurable_covStatistic score hscore u a Jc hx hc (dirApproxV3KLMeasurable_pairs score hscore hG)
    ).const_mul (Real.sqrt 2)⁻¹

/-- The second moment statistic of an antithetic cache-centred run is measurable. -/
theorem dirApproxV3KLMeasurable_momentStatistic (u a v : ℝ) (Jc : ℕ) {x c cache : Ω → EuclideanSpace ℝ ι}
    {G : Ω → Fin Jc → EuclideanSpace ℝ ι} (hx : Measurable x) (hc : Measurable c)
    (hcache : Measurable cache) (hG : Measurable G) :
    Measurable (fun ω => dirApproxMomentStatistic v (cache ω)
      (Tests.runCovarianceAntithetic (Oracle.normalizedField score) u a (x ω) (c ω) Jc (G ω))) := by
  unfold dirApproxMomentStatistic
  have hs := dirApproxV3KLMeasurable_covStatistic score hscore u a Jc hx hc hG
  have hp := dirApproxV3Measurable_firstProbe score hscore u a Jc hx hc
    (dirApproxV3KLMeasurable_pairs score hscore hG)
  exact (hs.const_mul _).add (((hp.const_smul v⁻¹).sub hcache).norm.pow_const 2)

section Aux
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) {z m : Ω → EuclideanSpace ℝ ι}

/-- The decision of the second moment test at one auxiliary point is measurable. -/
theorem dirApproxV3KLMeasurable_auxAccept {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → Fin P.Jcov → EuclideanSpace ℝ ι}
    (hgc : Measurable gc) (k : Posterior.HullIndex P.J) :
    Measurable (fun ω => dirApproxV3AuxAccept P h (m ω)
      (dirApproxV3KLAuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score (gc ω) k)) := by
  have hx : Measurable (fun ω => dirApproxAuxQueryPoint P hJ h (z ω) (m ω) (d ω) k) := by
    unfold dirApproxAuxQueryPoint Tests.cachedEulerPoint
    exact (hz.add (hm.const_smul (_ : ℝ))).add
      ((measurable_coarseCoefficient hJ hd k.1.1 k.1.2).const_smul (_ : ℝ))
  have hmom := dirApproxV3KLMeasurable_momentStatistic score hscore (s + 3 * h) P.a (Real.exp (3 * h))
    P.Jcov hx (c := fun ω => dirApproxV3LookAheadCenter h (m ω))
    (by unfold dirApproxV3LookAheadCenter; exact hm.const_smul (Real.exp (3 * h))) hm hgc
  exact approxMeasurable_accepts hmom P.κmom P.L

/-- The pass flag of a whole auxiliary block is measurable. -/
theorem dirApproxV3KLMeasurable_auxBlockFlag {d : Ω → CoarseArray P.J ι} (hz : Measurable z)
    (hm : Measurable m) (hd : Measurable d)
    {gc : Ω → Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι}
    (hgc : ∀ p, Measurable (fun ω => gc ω p)) :
    Measurable (fun ω => (dirApproxV3KLAuxBlockPotential P hJ s h (z ω) (m ω) (d ω) score (gc ω)).1) := by
  unfold dirApproxV3KLAuxBlockPotential
  exact dirApproxMeasurable_untilRejectFlag (fun ω => dirApproxV3AuxAccept P h (m ω)) (2 * P.J ^ 2)
    (fun l ω => dirApproxV3KLAuxPotentialRecord P hJ s h (z ω) (m ω) (d ω) score
      (gc ω ((coarseAuxOrdinal P.J).symm l)) ((coarseAuxOrdinal P.J).symm l))
    (fun l => dirApproxV3KLMeasurable_auxAccept score hscore P hJ s h hz hm hd (hgc _) _)

end Aux

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  {z m : Ω → EuclideanSpace ℝ ι} {sd : Ω → DirApproxV3KLSeeds P ι}

/-- **The pass flag and the stored curve of the loop are measurable** in the starting point, the cache and all draws, for every
measurable stored curve before the first round. -/
theorem dirApproxV3KLMeasurable_loop (hz : Measurable z) (hm : Measurable m)
    (hr : ∀ k i j, Measurable (fun ω => (sd ω).rounds k i j))
    (hac : ∀ k p, Measurable (fun ω => (sd ω).auxGauss k p)) (n : ℕ) :
    ∀ (k₀ : ℕ) (previous : Ω → CoarseStored P.J ι), Measurable previous →
      Measurable (fun ω => (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
        (previous ω)).1) ∧
      Measurable (fun ω => (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n k₀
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
    have hflag := dirApproxV3KLMeasurable_auxBlockFlag score hscore P hJ s h hz hm hd
      (gc := fun ω => (sd ω).auxGauss k₀) (fun p => hac k₀ p)
    have hset : MeasurableSet {ω | (dirApproxV3KLAuxBlockPotential P hJ s h (z ω) (m ω)
        (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
        ((sd ω).auxGauss k₀)).1 = true} := hflag (measurableSet_singleton true)
    have ht := ih (k₀ + 1) (fun ω => some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score
      (previous ω) ((sd ω).rounds k₀))) (measurable_someCoarse hd)
    refine ⟨?_, ?_⟩
    · have e : (fun ω => (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).1) = fun ω =>
          if (dirApproxV3KLAuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxGauss k₀)).1 = true then
            (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).1
          else false := by
        funext ω
        simp only [dirApproxV3KLLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.1 measurable_const
    · have e : (fun ω => (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score (n + 1) k₀
          (previous ω)).2.1) = fun ω =>
          if (dirApproxV3KLAuxBlockPotential P hJ s h (z ω) (m ω)
            (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω) ((sd ω).rounds k₀)) score
            ((sd ω).auxGauss k₀)).1 = true then
            (dirApproxV3KLLoopPotential P hJ s h (z ω) (m ω) (sd ω) score n (k₀ + 1)
              (some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
                ((sd ω).rounds k₀)))).2.1
          else some (dirApproxV3RoundData hJ s h (z ω) (m ω) P.a score (previous ω)
            ((sd ω).rounds k₀)) := by
        funext ω
        simp only [dirApproxV3KLLoopPotential]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hset ht.2 (measurable_someCoarse hd)

end Loop

end AuxLoop

/-! ### Flat seeds: decisions and reach on `E × flat seeds` -/

section Flat
variable {Ω : Type*} [MeasurableSpace Ω]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))
variable (P : DirApproxParams)

omit score in
theorem dirApproxV3KLMeasurable_and {f g : Ω → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => f ω && g ω) := by
  refine measurable_to_bool ?_
  have : (fun ω => f ω && g ω) ⁻¹' {true} = f ⁻¹' {true} ∩ g ⁻¹' {true} := by
    ext ω; simp
  rw [this]
  exact (hf (measurableSet_singleton true)).inter (hg (measurableSet_singleton true))

omit score in
theorem dirApproxV3KL_measurable_flat_field {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F)
    (σ : DirApproxV3KLSlot P) : Measurable (fun ω => F ω σ) :=
  (measurable_pi_apply σ).comp hF

omit score in
theorem dirApproxV3KL_measurable_gauss {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F)
    (i : Fin P.Jcov) (j : Fin (P.J + 2)) :
    Measurable (fun ω => (dirApproxV3KLToSeeds (F ω)).gauss i j) := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [dirApproxV3KLToSeeds, Fin.cases_zero]
    exact (measurable_pi_apply i).comp (dirApproxV3KL_measurable_flat_field P hF .startCov)
  · simp only [dirApproxV3KLToSeeds, Fin.cases_succ]
    exact (measurable_pi_apply i).comp (dirApproxV3KL_measurable_flat_field P hF (.eulerCov l))

omit score in
theorem dirApproxV3KL_measurable_pair {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F)
    (j : Fin (P.J + 2)) :
    Measurable (fun ω => dirApproxV3KLPair (dirApproxV3KLToSeeds (F ω)) j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have := dirApproxV3KL_measurable_gauss P hF i j
  exact this.prodMk this.neg

omit score in
theorem dirApproxV3KL_measurable_dirs {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F)
    (j : Fin (P.J + 2)) :
    Measurable (fun ω => dirApproxV3KLDirs (dirApproxV3KLToSeeds (F ω)) j) :=
  measurable_pi_iff.mpr fun i => dirApproxV3KL_measurable_gauss P hF i j

omit score in
theorem dirApproxV3KL_measurable_auxGauss {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F)
    (k : ℕ) (p : Posterior.HullIndex P.J) :
    Measurable (fun ω => (dirApproxV3KLToSeeds (F ω)).auxGauss k p) := by
  by_cases hk : k < P.K
  · simp only [dirApproxV3KLToSeeds, hk, dite_true]
    exact dirApproxV3KL_measurable_flat_field P hF (.auxCov ⟨k, hk⟩ p)
  · simp only [dirApproxV3KLToSeeds, hk, dite_false]
    exact measurable_const

omit score in
/-- **The seeds read by the (unchanged) v3 loop and residual programs are measurable in the flat seed family.** -/
theorem dirApproxV3KL_seedsMeasurable {F : Ω → DirApproxV3KLFlat P ι} (hF : Measurable F) :
    DirApproxV3SeedsMeasurable P (fun ω => (dirApproxV3KLToSeeds (F ω)).toV3) where
  startCov := dirApproxV3KL_measurable_pair P hF 0
  eulerCov := dirApproxV3KL_measurable_pair P hF (Fin.last _)
  mixed := measurable_const
  rounds k i j := by
    by_cases hk : k < P.K
    · simp only [DirApproxV3KLSeeds.toV3, dirApproxV3KLToSeeds, hk, dite_true]
      exact dirApproxV3KL_measurable_flat_field P hF (.node ⟨k, hk⟩ i j)
    · simp only [DirApproxV3KLSeeds.toV3, dirApproxV3KLToSeeds, hk, dite_false]
      exact measurable_const
  auxCov k p := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hk : k < P.K
    · simp only [DirApproxV3KLSeeds.toV3, dirApproxV3KLToSeeds, hk, dite_true]
      have := (measurable_pi_apply i).comp (dirApproxV3KL_measurable_flat_field P hF (.auxCov ⟨k, hk⟩ p))
      exact this.prodMk this.neg
    · simp only [DirApproxV3KLSeeds.toV3, dirApproxV3KLToSeeds, hk, dite_false]
      exact measurable_const
  residual i j := dirApproxV3KL_measurable_flat_field P hF (.validation i j)

omit score in
theorem dirApproxV3KL_seedsMeasurable_prod :
    DirApproxV3SeedsMeasurable P
      (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3) :=
  dirApproxV3KL_seedsMeasurable P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2) measurable_snd

include hscore

omit hscore in
/-- The forward KL decision of the virtual chain equals the acceptance of `approxKLFieldStatistic` of the score field. -/
theorem dirApproxV3KLVKLDecision_eq_field (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) :
    dirApproxV3KLVKLDecision P s h score z sd =
      approxAccepts (Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J
        P.Jcov z (dirApproxV3Cache score s z) sd.gauss) P.κmix P.ℓmix := by
  unfold dirApproxV3KLVKLDecision dirApproxV3KLAccept dirApproxV3KLVStart dirApproxV3KLVEulerRecords
  rw [dirApproxV3KLStatistic_eq_field P s h z sd score (dirApproxV3Cache score s z)]

variable (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)

/-- **Every decision of the virtual chain is measurable on `E × flat seeds`.** -/
theorem dirApproxV3KL_measurable_decision (σ : DirApproxV3KLSlot P) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) σ) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirApproxV3Cache score s q.1) :=
    dirApproxV3Measurable_cache score hscore s measurable_fst
  cases σ with
  | cache => exact measurable_const
  | startCov =>
    exact approxMeasurable_accepts (dirApproxV3KLMeasurable_covStatistic score hscore s P.a P.Jcov
      measurable_fst hc (dirApproxV3KL_measurable_dirs P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        q.2) measurable_snd 0)) _ _
  | eulerCov l =>
    have hF : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2) := measurable_snd
    have hx : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) := by
      unfold dirApproxV3KLPoint Tests.approxKLPoint
      exact measurable_fst.add (hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J l.succ - 1))
    have hcen : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) := by
      unfold dirApproxV3KLCenter dirApproxV3KLScale
      exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J l.succ)
    have hmom := dirApproxV3KLMeasurable_momentStatistic score hscore (dirApproxV3KLTime P s h l.succ) P.a
      (dirApproxV3KLScale P h l.succ) P.Jcov hx hcen hc
      (dirApproxV3KL_measurable_dirs P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2)
        hF l.succ)
    have hstat : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        approxAccepts (dirApproxV3KLVEulerStat P s h score q.1 (dirApproxV3KLToSeeds q.2) l) P.κmom P.L) :=
      approxMeasurable_accepts hmom _ _
    by_cases hl : l = Fin.last P.J
    · subst hl
      have hkl : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
          dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
        simp only [dirApproxV3KLVKLDecision_eq_field score P]
        refine approxMeasurable_accepts (dirApproxV3KLMeasurable_fieldStatistic score hscore s _ P.a P.J P.Jcov
          measurable_fst hc (fun i j => dirApproxV3KL_measurable_gauss P (F := fun q : EuclideanSpace ℝ ι ×
            DirApproxV3KLFlat P ι => q.2) measurable_snd i j)) _ _
      simp only [dirApproxV3KLDecision, ite_true]
      exact dirApproxV3KLMeasurable_and hstat hkl
    · simp only [dirApproxV3KLDecision, hl, ite_false, Bool.and_true]
      exact hstat
  | node k i j => exact measurable_const
  | auxCov kk p =>
    have hrd : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3VRoundData P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk) :=
      dirApproxV3Measurable_roundData score hscore hJ s h P.a measurable_fst hc
        (dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
          (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
          (fun k i j => hsd.rounds k i j) kk)
        (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds kk)
        (fun i j => hsd.rounds kk i j)
    have hx : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) := by
      unfold dirApproxV3VAuxPoint dirApproxAuxQueryPoint Tests.cachedEulerPoint
      exact (measurable_fst.add (hc.const_smul (Real.exp (3 * h) - 1))).add
        ((measurable_coarseCoefficient hJ hrd p.1.1 p.1.2).const_smul
          (Posterior.hullAuxSign p.2 * (P.Cstar * h * (P.J : ℝ) ^ 2 * P.ρ ^ p.1.2.val)))
    have hcen : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) := by
      unfold dirApproxV3LookAheadCenter
      exact hc.const_smul (Real.exp (3 * h))
    exact approxMeasurable_accepts (dirApproxV3KLMeasurable_momentStatistic score hscore (s + 3 * h) P.a
      (Real.exp (3 * h)) P.Jcov hx hcen hc
      (dirApproxV3KL_measurable_auxGauss P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2)
        measurable_snd kk p)) _ _
  | validation i j => exact measurable_const

theorem dirApproxV3KL_measurableSet_decisionSet (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirApproxV3KLDecisionSet P hJ s h score σ) :=
  dirApproxV3KL_measurable_decision score hscore P hJ s h σ (measurableSet_singleton true)

theorem dirApproxV3KL_measurableSet_reach (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirApproxV3KLReach P hJ s h score σ) := by
  have : dirApproxV3KLReach P hJ s h score σ =
      ⋂ τ : DirApproxV3KLSlot P, ⋂ (_ : τ < σ), dirApproxV3KLDecisionSet P hJ s h score τ := by
    ext q; simp [dirApproxV3KLReach]
  rw [this]
  exact MeasurableSet.iInter fun τ => MeasurableSet.iInter fun _ =>
    dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h τ

/-- The residual decision is measurable on `E × flat seeds`. -/
theorem dirApproxV3KL_measurable_residualDecision :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3KLResidualDecision P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirApproxV3Cache score s q.1) :=
    dirApproxV3Measurable_cache score hscore s measurable_fst
  have hst : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K) :=
    dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
      (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
      (fun k i j => hsd.rounds k i j) P.K
  have hres := dirApproxV3Measurable_residualStatistic score hscore hJ hNv s h P.a measurable_fst hc hst
    (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.residual)
    hsd.residual
  exact approxMeasurable_accepts hres P.κres P.ε

/-- **The decision of the coarse step is measurable on `E × flat seeds`.** -/
theorem dirApproxV3KL_measurable_accepted (ha : 0 < P.a) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      (dirApproxV3KLCoarsePotential P hJ hNv s h q.1 (dirApproxV3KLToSeeds q.2) score).accepted) := by
  refine measurable_to_bool ?_
  have : (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      (dirApproxV3KLCoarsePotential P hJ hNv s h q.1 (dirApproxV3KLToSeeds q.2) score).accepted) ⁻¹' {true} =
      (⋂ σ : DirApproxV3KLSlot P, dirApproxV3KLDecisionSet P hJ s h score σ) ∩
        (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
          dirApproxV3KLResidualDecision P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2)) ⁻¹' {true} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
    exact dirApproxV3KL_accepted_iff P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) ha
  rw [this]
  exact (MeasurableSet.iInter fun σ => dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h σ).inter
    (dirApproxV3KL_measurable_residualDecision score hscore P hJ hNv s h (measurableSet_singleton true))

/-- The stored curve of the unconditional chain (the stored predictor on the event that all decisions are `true`) is measurable
on `E × flat seeds`. -/
theorem dirApproxV3KL_measurable_storedBefore (k : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirApproxV3Cache score s q.1) :=
    dirApproxV3Measurable_cache score hscore s measurable_fst
  exact dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
    (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
    (fun k i j => hsd.rounds k i j) k

end Flat

end SqrtDiffusion.Algorithm.Execution
