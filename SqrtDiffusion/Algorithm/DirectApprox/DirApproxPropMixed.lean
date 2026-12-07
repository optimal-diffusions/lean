import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropStage
import SqrtDiffusion.Tests.MixedTimeDecisionAssembly
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy

/-!
# Direct route, propagation: the stage budget of the mixed-time test

Manuscript: proof of `lem:propagation` (mixed-time test after the Euler look-ahead test) and of
`lem:mixed-time`, `lem:mixed-time-score`.  This module supplies the mixed-time side-condition set
`dirPropMixedSide` and its fresh-draw budget `e^{-p}`, so that `dirProp_union_flag_le`
(`DirApproxPropStage.lean`) has no open mixed-time input (`dirProp_union_flag_le_mixed`).

* Localization side condition `dirPropMixedLoc`: the source moment conditions
  `mixedTimeMomentConditions` at the two nominal points `(s, z)` and `(s + 3h, Z^E(u₊))` with the cache; a
  history condition.  Its measurability uses `ProbabilityTheory.measurableSet_kernel_integrable`.
* Score side condition `dirPropMixedScore`: the manuscript's requirement that the computed statistic
  differs from its exact-score counterpart (same four query points, same cache) by at most `η_mix`, a fixed
  small fraction of `𝔏₂⁻¹` (`prop:predictor-certificate`, "Prescribed score error bounds").
* `dirProp_slice_mixed`: at every history the probability of a false acceptance is at most `e^{-p}`
  (`Tests.exactMixedTimeStatistic_source_memLp_bound` and the real order tail), the conclusion being
  `J(ν_{s,z}, ν_{s+3h,Z^E(u₊)}) ≤ j₀ = κ_mix ℓ_mix + e · B_src + η_mix`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly SqrtDiffusion.Tests
universe u

/-- The constants of the mixed-time stage: tail exponent `p`, moment constants `c₀, C₀, D, L_cov`, the
conditioning rate, and the prescribed statistic error `η_mix`. -/
structure DirPropMixedConsts where
  p : ℝ
  c0 : ℝ
  C0 : ℝ
  rate : ℝ
  D : ℝ
  Lcov : ℝ
  ηmix : ℝ

/-- The numerical guards of `exactMixedTimeStatistic_source_memLp_bound` (parameter-level inequalities). -/
structure DirPropMixedGuards (P : DirApproxParams) (k : DirPropMixedConsts) (h : ℝ) : Prop where
  hh : 0 ≤ h
  hupper : 3 * h ≤ Real.log 2
  ha : 0 < P.a
  hp : 2 ≤ k.p
  hc0 : 0 < k.c0
  hD : 1 ≤ k.D
  hrate : 0 ≤ k.rate
  hK0 : 1 ≤ k.C0 * k.D
  hL : 1 ≤ k.Lcov
  hLD : k.Lcov ≤ k.D
  hprec : P.a * k.p ^ 2 * k.D ≤ Posterior.conditioningPrecisionThreshold (k.c0 / 2)
    (Posterior.conditioningRadiusCoefficient (k.c0 / 2) (k.C0 + k.c0) k.rate)

/-- The mixed-time budget `e^{-p}`. -/
def dirPropMixedBudget (k : DirPropMixedConsts) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-k.p))

section Meas

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem measurableSet_mixedMomentConditions (s w c0 C0 D Lcov : ℝ) {Ω' : Type*} [MeasurableSpace Ω']
    {z cache : Ω' → EuclideanSpace ℝ ι} (hz : Measurable z) (hc : Measurable cache) :
    MeasurableSet {q | mixedTimeMomentConditions prior s (z q) (cache q) w c0 C0 D Lcov} := by
  have hx : Measurable (fun q => cachedEulerPoint (z q) (cache q) w) := by
    unfold cachedEulerPoint; fun_prop
  -- the first two conjuncts
  have h1 : MeasurableSet {q | ‖mixedTimeMeanOffset prior s (z q) (cache q) w‖ ^ 2 ≤ Lcov} :=
    measurableSet_le ((measurable_historyMeanOffset prior s w z cache hz hc).norm.pow_const 2) measurable_const
  have h2 : MeasurableSet {q | Real.sqrt (Posterior.frobeniusSq
      (mixedTimeCovarianceMatrix prior s (z q) (cache q) w)) ≤ Lcov} := by
    unfold Posterior.frobeniusSq
    exact measurableSet_le (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
      (measurable_historyCovarianceEntry prior s w z cache hz hc i j).pow_const 2))).sqrt measurable_const
  -- the exponential moment conjuncts
  let η : Kernel Ω' (EuclideanSpace ℝ ι) :=
    (Channel.posteriorKernel prior).comap (fun q => (s + Real.log w, cachedEulerPoint (z q) (cache q) w))
      (measurable_const.prodMk hx)
  have hη : ∀ q, η q = Channel.posterior prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w) :=
    fun q => rfl
  have hU : Measurable (fun p : Ω' × EuclideanSpace ℝ ι =>
      Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint (z p.1) (cache p.1) w) p.2) :=
    (Channel.measurable_posteriorFluctuation prior).comp
      ((measurable_const.prodMk (hx.comp measurable_fst)).prodMk measurable_snd)
  have hm : Measurable (fun q => Channel.posteriorMean prior (s + Real.log w)
      (cachedEulerPoint (z q) (cache q) w)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hx)
  have hr : Measurable (fun p : Ω' × EuclideanSpace ℝ ι => mixedTimeResidual prior s (z p.1) (cache p.1) w) := by
    unfold mixedTimeResidual
    exact ((hx.sub hm).comp measurable_fst)
  have hf : Measurable (fun p : Ω' × EuclideanSpace ℝ ι => Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s (z p.1) (cache p.1) w)
      (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint (z p.1) (cache p.1) w) p.2))) := by
    have hcont : Continuous (fun t : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => fluctuationStatistic t.1 t.2) := by
      unfold fluctuationStatistic; fun_prop
    exact (measurable_const.mul (hcont.measurable.comp (hr.prodMk hU))).exp
  have hint : MeasurableSet {q | Integrable (fun y => Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s (z q) (cache q) w)
      (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w) y)))
      (Channel.posterior prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w))} := by
    have := measurableSet_kernel_integrable (κ := η) (f := fun q y => Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s (z q) (cache q) w)
      (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w) y)))
      hf.stronglyMeasurable
    simpa only [hη] using this
  have hbd : MeasurableSet {q | (∫ y, Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s (z q) (cache q) w)
      (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w) y))
      ∂Channel.posterior prior (s + Real.log w) (cachedEulerPoint (z q) (cache q) w)) ≤ Real.exp (C0 * D)} := by
    have := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
    simp only [hη] at this
    exact measurableSet_le this measurable_const
  exact h1.inter (h2.inter (hint.inter hbd))

end Meas

section Mixed

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirPropMixedConsts)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- **Localization side condition of the mixed-time test**: the source moment conditions at the two nominal
points, with the cache of the history. -/
def dirPropMixedLoc : Set Ω :=
  {q | ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
    mixedTimeMomentConditions prior s q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) w k.c0
      k.C0 k.D k.Lcov}

/-- **Score side condition of the mixed-time test**: the computed statistic is within `η_mix` of its exact-score
counterpart (same four query points, same cache, same Gaussian pair). -/
def dirPropMixedScore : Set Ω :=
  {q | |approximateMixedTimeStatistic (Oracle.normalizedField score) s q.1
      (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) (Real.exp (3 * h)) P.a (q.2 .mixed) -
    exactMixedTimeStatistic prior s q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
      (Real.exp (3 * h)) P.a (q.2 .mixed)| ≤ k.ηmix}

/-- The side condition at the mixed-time slot. -/
def dirPropMixedSide : Set Ω := dirPropMixedLoc prior P s h score k ∩ dirPropMixedScore prior P s h score k

variable {P k}

theorem measurableSet_dirPropMixedSide (hscore : Measurable (Function.uncurry score)) :
    MeasurableSet (dirPropMixedSide prior P s h score k) := by
  have hc := dirApprox_measurable_cache P s score hscore (ι := ι)
  have hLoc : MeasurableSet (dirPropMixedLoc prior P s h score k) := by
    have : dirPropMixedLoc prior P s h score k =
        {q : Ω | mixedTimeMomentConditions prior s q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) 1
            k.c0 k.C0 k.D k.Lcov} ∩
          {q : Ω | mixedTimeMomentConditions prior s q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
            (Real.exp (3 * h)) k.c0 k.C0 k.D k.Lcov} := by
      ext q
      simp only [dirPropMixedLoc, mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro hq; exact ⟨hq 1 (Or.inl rfl), hq _ (Or.inr rfl)⟩
      · rintro ⟨h1, h2⟩ w hw
        rcases hw with rfl | rfl
        · exact h1
        · exact h2
    rw [this]
    exact (measurableSet_mixedMomentConditions prior s 1 _ _ _ _ measurable_fst hc).inter
      (measurableSet_mixedMomentConditions prior s _ _ _ _ _ measurable_fst hc)
  have hScore : MeasurableSet (dirPropMixedScore prior P s h score k) := by
    have hfield := Oracle.measurable_normalizedField hscore
    have hf : ∀ t : ℝ, Measurable (Oracle.normalizedField score t) := fun t =>
      hfield.comp (measurable_const.prodMk measurable_id)
    have hz : Measurable (fun q : Ω => q.1) := measurable_fst
    have g1 : Measurable (fun q : Ω => (q.2 (.mixed : DirApproxSlot P)).1) :=
      measurable_fst.comp ((measurable_pi_apply (.mixed : DirApproxSlot P)).comp measurable_snd)
    have g2 : Measurable (fun q : Ω => (q.2 (.mixed : DirApproxSlot P)).2) :=
      measurable_snd.comp ((measurable_pi_apply (.mixed : DirApproxSlot P)).comp measurable_snd)
    have ap := measurable_historyApproximateComponent (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a
      (fun q : Ω => q.1) _ _ hz hc g2 (hf _)
    have a1 := measurable_historyApproximateComponent (Oracle.normalizedField score) s 1 P.a
      (fun q : Ω => q.1) _ _ hz hc g1 (hf _)
    have ep := measurable_historyExactComponent prior s (Real.exp (3 * h)) P.a
      (fun q : Ω => q.1) _ _ hz hc g2
    have e1 := measurable_historyExactComponent prior s 1 P.a
      (fun q : Ω => q.1) _ _ hz hc g1
    have happ : Measurable (fun q : Ω => approximateMixedTimeStatistic (Oracle.normalizedField score) s q.1
        (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) (Real.exp (3 * h)) P.a (q.2 .mixed)) :=
      (ap.sub a1).const_smul (Real.exp (3 * h) - 1)
    have hex : Measurable (fun q : Ω => exactMixedTimeStatistic prior s q.1
        (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) (Real.exp (3 * h)) P.a (q.2 .mixed)) :=
      (ep.sub e1).const_smul (Real.exp (3 * h) - 1)
    have hd : Measurable (fun q : Ω => approximateMixedTimeStatistic (Oracle.normalizedField score) s q.1
        (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)) (Real.exp (3 * h)) P.a (q.2 .mixed) -
        exactMixedTimeStatistic prior s q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
          (Real.exp (3 * h)) P.a (q.2 .mixed)) := happ.sub hex
    exact measurableSet_le (by simpa only [Real.norm_eq_abs] using hd.norm) measurable_const
  exact hLoc.inter hScore

/-- The exceptional set of the mixed-time statistic at a fixed history `(z, cache)`: the exact-score statistic
is far from the Jeffreys divergence. -/
def dirPropMixedBad (h : ℝ) (z cache : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {g | Real.exp 1 * mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov <
    |exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) P.a g -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal|}

/-- **Mass of the mixed-time exceptional set**: `e^{-p}` at every history satisfying the source moment
conditions. -/
theorem dirPropMixedBad_measure_le (hG : DirPropMixedGuards P k h) (z cache : EuclideanSpace ℝ ι)
    (hm : ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z cache w k.c0 k.C0 k.D k.Lcov) :
    dirApproxGaussPair ι (dirPropMixedBad prior s h (P := P) (k := k) z cache) ≤ dirPropMixedBudget k := by
  have hactual := exactMixedTimeStatistic_source_memLp_bound prior s z cache h P.a k.p k.c0 k.C0 k.rate k.D
    k.Lcov hG.hh hG.hupper hG.ha hG.hp hG.hc0 hG.hD hG.hrate hG.hK0 hG.hL hG.hLD hm hG.hprec
  have hB : 0 < mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov := by
    have hC0 : 0 ≤ k.C0 := by nlinarith [hG.hK0, hG.hD]
    have := hG.hc0
    unfold mixedTimeSourceBudget
    have hh := hG.hh
    have := hG.hp
    have hL := hG.hL
    have hD := hG.hD
    positivity
  have ht := Oracle.real_order_norm_tail ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))
    (fun g => exactMixedTimeStatistic prior s z cache (Real.exp (3 * h)) P.a g -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal)
    k.p _ (Real.exp 1) (by linarith [hG.hp]) hB (Real.exp_pos _) hactual.2
  unfold dirPropMixedBad dirPropMixedBudget dirApproxGaussPair
  simpa only [Real.norm_eq_abs, Set.preimage, Set.mem_ofPred_eq, ENNReal.ofReal_rpow_of_pos (Real.exp_pos 1),
    ← Real.exp_mul, one_mul] using ht

end Mixed

section Slice

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (km : DirPropConsts) {k : DirPropMixedConsts}

/-- The exceptional set when the localization side condition holds at the history, and `∅` otherwise. -/
def dirPropMixedBadOrEmpty (h : ℝ) (z cache : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  if ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z cache w k.c0 k.C0 k.D k.Lcov
  then dirPropMixedBad prior s h (P := P) (k := k) z cache else ∅

theorem dirPropMixedBadOrEmpty_measure_le (hG : DirPropMixedGuards P k h) (z cache : EuclideanSpace ℝ ι) :
    dirApproxGaussPair ι (dirPropMixedBadOrEmpty prior s h (P := P) (k := k) z cache) ≤
      dirPropMixedBudget k := by
  unfold dirPropMixedBadOrEmpty
  split_ifs with hm
  · exact dirPropMixedBad_measure_le prior s h hG z cache hm
  · simp

variable (Ec j0 : ℝ)

/-- A false acceptance at the mixed-time slot lies in the exceptional set, provided
`j₀ ≥ κ_mix ℓ_mix + e B_src + η_mix`. -/
theorem dirProp_mixed_flag_subset
    (hj0 : P.κmix * P.ℓmix + Real.exp 1 * mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov +
      k.ηmix ≤ j0)
    (f : DirApproxFlat P ι) (z : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.mixed : DirApproxSlot P) g) ∈
      dirCertFlag prior P hJ s h score Ec j0
        (dirPropSide prior P hJ s h score km (dirPropMixedSide prior P s h score k)) .mixed) :
    g ∈ dirPropMixedBadOrEmpty prior s h (P := P) (k := k) z (dirApproxVCache P s score z (dirApproxToSeeds f)) := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.mixed : DirApproxSlot P) g with hf'
  have hg : (dirApproxToSeeds f').mixed = g := by simp [dirApproxToSeeds, hf']
  have hbefore : ∀ u, u < (.mixed : DirApproxSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hcache := dirProp_cache_congr_before s score z (σ := .mixed) (by nofun) hbefore
  have hdec' : dirApproxDecision P hJ s h score z (dirApproxToSeeds f') .mixed = true := hdec
  have hacc : approximateMixedTimeStatistic (Oracle.normalizedField score) s z
      (dirApproxVCache P s score z (dirApproxToSeeds f')) (Real.exp (3 * h)) P.a g ≤ P.κmix * P.ℓmix := by
    have : approxAccepts (dirApproxVMixed P s h score z (dirApproxToSeeds f')).statistic P.κmix P.ℓmix = true :=
      hdec'
    have h2 := (approxAccepts_iff _ _ _).1 this
    have h3 : (dirApproxVMixed P s h score z (dirApproxToSeeds f')).statistic =
        approximateMixedTimeStatistic (Oracle.normalizedField score) s z
          (dirApproxVCache P s score z (dirApproxToSeeds f')) (Real.exp (3 * h)) P.a
          (dirApproxToSeeds f').mixed := rfl
    rw [h3, hg] at h2
    exact h2
  obtain ⟨hloc, hscore⟩ := hside
  have hloc' : ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z (dirApproxVCache P s score z (dirApproxToSeeds f)) w k.c0 k.C0 k.D
        k.Lcov := by
    intro w hw
    rw [hcache]
    exact hloc w hw
  have hscore' : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z (dirApproxToSeeds f')) (Real.exp (3 * h)) P.a g -
      exactMixedTimeStatistic prior s z (dirApproxVCache P s score z (dirApproxToSeeds f'))
        (Real.exp (3 * h)) P.a g| ≤ k.ηmix := by
    have h1 : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache P s score z (dirApproxToSeeds f')) (Real.exp (3 * h)) P.a (f' (.mixed : DirApproxSlot P)) -
      exactMixedTimeStatistic prior s z (dirApproxVCache P s score z (dirApproxToSeeds f'))
        (Real.exp (3 * h)) P.a (f' (.mixed : DirApproxSlot P))| ≤ k.ηmix := hscore
    simpa [hf'] using h1
  have hncl' : ¬ (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f')))).toReal ≤ j0 := hncl
  have hEuler : dirApproxVEulerPoint P s h score z (dirApproxToSeeds f') =
      cachedEulerPoint z (dirApproxVCache P s score z (dirApproxToSeeds f')) (Real.exp (3 * h)) := rfl
  rw [hEuler] at hncl'
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  unfold dirPropMixedBadOrEmpty
  have hif : (if ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s z (dirApproxVCache P s score z (dirApproxToSeeds f)) w k.c0 k.C0 k.D
        k.Lcov then dirPropMixedBad prior s h (P := P) (k := k) z (dirApproxVCache P s score z (dirApproxToSeeds f))
      else (∅ : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) =
      dirPropMixedBad prior s h (P := P) (k := k) z (dirApproxVCache P s score z (dirApproxToSeeds f)) :=
    ite_eq_left_iff.2 (fun hn => absurd hloc' hn)
  rw [hif]
  by_contra hnb
  have hnb' : |exactMixedTimeStatistic prior s z (dirApproxVCache P s score z (dirApproxToSeeds f))
      (Real.exp (3 * h)) P.a g -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z (dirApproxVCache P s score z (dirApproxToSeeds f)) (Real.exp (3 * h))))).toReal| ≤
      Real.exp 1 * mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov := le_of_not_gt hnb
  rw [hlog, hcache] at hnb'
  apply hncl'
  have e1 := (abs_le.mp hnb').1
  have e2 := (abs_le.mp hscore').2
  have e3 := (abs_le.mp hscore').1
  linarith

theorem dirProp_slice_mixed (hG : DirPropMixedGuards P k h)
    (hj0 : P.κmix * P.ℓmix + Real.exp 1 * mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov +
      k.ηmix ≤ j0)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) .mixed
      (dirCertFlag prior P hJ s h score Ec j0
        (dirPropSide prior P hJ s h score km (dirPropMixedSide prior P s h score k)) .mixed) q ≤
      dirPropMixedBudget k :=
  dirCert_slice_le_of_sound prior P hJ s h score Ec j0
    (dirPropSide prior P hJ s h score km (dirPropMixedSide prior P s h score k)) .mixed q
    (dirPropMixedBadOrEmpty prior s h (P := P) (k := k) q.1
      (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2)))
    (dirPropMixedBudget k)
    (dirPropMixedBadOrEmpty_measure_le prior s h hG _ _)
    (fun g hg => dirProp_mixed_flag_subset prior hJ s h score km Ec j0 hj0 q.2 q.1 g hg)

include hJ in
/-- **The union bound with every stage budget explicit**: second moment slots `dirPropMomBudget`, mixed-time
slot `e^{-p}`.  The probability that some reached stage has a false acceptance (accepted, localization and score
side conditions hold, conclusion fails) is at most `μ(univ) · ∑_σ δ_σ`. -/
theorem dirProp_union_flag_le_mixed (hG : DirPropMomGuards P km) (hGm : DirPropMixedGuards P k h)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hEc : Tests.approxMomProbeOffset P.a km.p (1 / 32) km.R km.cCov P.L km.κp +
      Tests.approxMomProbeSlope P.a km.p (1 / 32) km.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (hj0 : P.κmix * P.ℓmix + Real.exp 1 * mixedTimeSourceBudget h k.p k.c0 k.C0 k.rate k.D k.Lcov +
      k.ηmix ≤ j0)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩
          dirCertFlag prior P hJ s h score Ec j0
            (dirPropSide prior P hJ s h score km (dirPropMixedSide prior P s h score k)) σ) ≤
      μ univ * ∑ σ, dirPropStageBudget P km (dirPropMixedBudget k) σ := by
  refine dirProp_union_flag_le hJ s h score Ec j0 hG hscore hh h3
    hEc μ (measurableSet_dirPropMixedSide prior s h score hscore) ?_ (dirPropMixedBudget k)
    (fun q => dirProp_slice_mixed prior hJ s h score km Ec j0 hGm hj0 q)
  intro z f f' hff
  have hcache := dirProp_cache_congr_before s score z (σ := (.mixed : DirApproxSlot P)) (by nofun)
    (f := f) (f' := f') (fun u hu => hff u hu.le)
  have hg : f .mixed = f' .mixed := hff _ le_rfl
  simp only [dirPropMixedSide, dirPropMixedLoc, dirPropMixedScore, mem_inter_iff, mem_ofPred_eq, hcache, hg]

end Slice

end SqrtDiffusion.Algorithm.DirectApprox
