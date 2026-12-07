import SqrtDiffusion.Tests.MixedTimeScoreAssembly

/-! # Actual mixed-time decisions on fixed-time fresh histories

Original posterior moment conditions and pre-draw nominal laws derive both
statistical and score exceptions. Adaptive time/schedule and predictor
certificate integration remain subsequent obligations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def mixedTimeHistoryJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : H → E) (h : H) : ℝ :=
  (jeffreysDiv (Channel.posterior prior s (z h))
    (Channel.posterior prior (s + Real.log v) (cachedEulerPoint (z h) (cache h) v))).toReal

def mixedTimeFreshExactStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache : H → E) (p : H × (E × E)) : ℝ :=
  exactMixedTimeStatistic prior s (z p.1) (cache p.1) v a p.2

def mixedTimeFreshApproximateStatistic (field : ℝ → E → E)
    (s v a : ℝ) (z cache : H → E) (p : H × (E × E)) : ℝ :=
  approximateMixedTimeStatistic field s (z p.1) (cache p.1) v a p.2

omit [MeasurableSpace H] in
theorem mixedTimeHistoryJeffreys_ne_top (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : H → E) (history : H) :
    jeffreysDiv (Channel.posterior prior s (z history))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint (z history) (cache history) v)) ≠ ∞ :=
  jeffreys_mixedTime_ne_top prior s (z history) (cache history) v

lemma measurable_historyMeanOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) :
    Measurable (fun h => mixedTimeMeanOffset prior s (z h) (cache h) v) := by
  have hx : Measurable (fun h => cachedEulerPoint (z h) (cache h) v) := by
    unfold cachedEulerPoint; fun_prop
  have hm : Measurable (fun h => Channel.posteriorMean prior (s + Real.log v)
      (cachedEulerPoint (z h) (cache h) v)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hx)
  exact (hm.const_smul v⁻¹).sub hc

/-- Actual covariance entries are measurable kernel integrals, even without prior moments. -/
lemma measurable_historyCovarianceEntry (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) (i j : ι) :
    Measurable (fun h => mixedTimeCovarianceMatrix prior s (z h) (cache h) v i j) := by
  let x : H → E := fun h => cachedEulerPoint (z h) (cache h) v
  have hx : Measurable x := by unfold x cachedEulerPoint; fun_prop
  let κ : Kernel H E := (Channel.posterior prior (s + Real.log v)).comap x hx
  have hm : Measurable (fun p : H × E => Channel.posteriorMean prior (s + Real.log v) (x p.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  have hU : Measurable (fun p : H × E => baseSignalFluctuation prior s (z p.1) (cache p.1) v p.2) :=
    (measurable_snd.const_smul (Real.exp s)).sub (hm.const_smul v⁻¹)
  have hf : StronglyMeasurable (fun p : H × E =>
      baseSignalFluctuation prior s (z p.1) (cache p.1) v p.2 i *
      baseSignalFluctuation prior s (z p.1) (cache p.1) v p.2 j) :=
    (((PiLp.continuous_apply 2 _ i).measurable.comp hU).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp hU)).stronglyMeasurable
  exact (hf.integral_kernel_prod_right' (κ := κ)).measurable

lemma measurable_historyCovarianceTrace (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) :
    Measurable (fun h => Matrix.trace (mixedTimeCovarianceMatrix prior s (z h) (cache h) v)) := by
  change Measurable (fun h => ∑ i, mixedTimeCovarianceMatrix prior s (z h) (cache h) v i i)
  exact Finset.measurable_sum _ (fun i _ => measurable_historyCovarianceEntry prior s v z cache hz hc i i)

set_option maxHeartbeats 1000000 in
lemma measurable_mixedTimeHistoryJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) :
    Measurable (mixedTimeHistoryJeffreys prior s v z cache) := by
  have hm := measurable_historyMeanOffset prior s v z cache hz hc
  have h1 := measurable_historyMeanOffset prior s 1 z cache hz hc
  have ht := measurable_historyCovarianceTrace prior s v z cache hz hc
  have ht1 := measurable_historyCovarianceTrace prior s 1 z cache hz hc
  unfold mixedTimeHistoryJeffreys
  simp_rw [toReal_jeffreys_mixedTime prior s _ _ hv]
  unfold cachedResidual
  fun_prop

lemma measurable_historyExactOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache g : H → E) (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g) :
    Measurable (fun h => mixedTimeExactOffset prior s (z h) (cache h) v a (g h)) := by
  have hq : Measurable (fun h => mixedTimeQuery (z h) (cache h) v a (g h)) := by
    unfold mixedTimeQuery cachedEulerPoint; fun_prop
  have hm : Measurable (fun h => Channel.posteriorMean prior (s + Real.log (mixedTimeQueryScale v a))
      (mixedTimeQuery (z h) (cache h) v a (g h))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq)
  exact (hm.const_smul (mixedTimeQueryScale v a)⁻¹).sub hc

lemma measurable_historyExactComponent (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache g : H → E) (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g) :
    Measurable (fun h => exactMixedTimeComponent prior s (z h) (cache h) v a (g h)) := by
  have hp := measurable_historyExactOffset prior s v a z cache g hz hc hg
  have hn := measurable_historyExactOffset prior s v a z cache (-g) hz hc hg.neg
  unfold exactMixedTimeComponent cachedResidual
  fun_prop

lemma measurable_mixedTimeFreshExactStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) :
    Measurable (mixedTimeFreshExactStatistic prior s v a z cache) := by
  have hp := measurable_historyExactComponent prior s v a (z ∘ Prod.fst) (cache ∘ Prod.fst)
    (fun p : H × (E × E) => p.2.2) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd.snd
  have h1 := measurable_historyExactComponent prior s 1 a (z ∘ Prod.fst) (cache ∘ Prod.fst)
    (fun p : H × (E × E) => p.2.1) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd.fst
  exact (hp.sub h1).const_smul (v - 1)

lemma measurable_historyApproximateComponent (field : ℝ → E → E) (s v a : ℝ)
    (z cache g : H → E) (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g)
    (hf : Measurable (field (s + Real.log (mixedTimeQueryScale v a)))) :
    Measurable (fun h => approximateMixedTimeComponent field s (z h) (cache h) v a (g h)) := by
  have hqp : Measurable (fun h => mixedTimeQuery (z h) (cache h) v a (g h)) := by
    unfold mixedTimeQuery cachedEulerPoint; fun_prop
  have hqn : Measurable (fun h => mixedTimeQuery (z h) (cache h) v a (-g h)) := by
    unfold mixedTimeQuery cachedEulerPoint; fun_prop
  have hp := hf.comp hqp
  have hn := hf.comp hqn
  unfold approximateMixedTimeComponent mixedTimeApproximateOffset cachedResidual
  fun_prop

lemma measurable_mixedTimeFreshApproximateStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (z cache : H → E) (hz : Measurable z) (hc : Measurable cache)
    (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j)) :
    Measurable (mixedTimeFreshApproximateStatistic field s v a z cache) := by
  have hfield (j : Bool) : Measurable (field (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))) := by
    have hm : Measurable (Channel.posteriorMean prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
    have heq : field (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) =
        mixedTimeHistoryScoreError prior field s v a j + Channel.posteriorMean prior
          (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) := by
      funext x
      simp only [Pi.add_apply, mixedTimeHistoryScoreError, sub_add_cancel]
    rw [heq]
    exact (he j).add hm
  have hp := measurable_historyApproximateComponent field s v a (z ∘ Prod.fst) (cache ∘ Prod.fst)
    (fun p : H × (E × E) => p.2.2) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd.snd (hfield true)
  have h1 := measurable_historyApproximateComponent field s 1 a (z ∘ Prod.fst) (cache ∘ Prod.fst)
    (fun p : H × (E × E) => p.2.1) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd.fst (hfield false)
  exact (hp.sub h1).const_smul (v - 1)

/-- Original a.e. posterior moments give the exact statistical exception on actual fresh histories. -/
theorem mixedTimeFreshExactStatistic_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (s h a p c0 C0 rate D Lcov : ℝ)
    (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0)
    (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ Lcov) (hLD : Lcov ≤ D)
    (z cache : H → E) (hz : Measurable z) (hc : Measurable cache)
    (hm : ∀ᵐ history ∂μ, ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s (z history) (cache history) w c0 C0 D Lcov)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)) :
    (μ.prod ((γ).prod γ)) {q | Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov <
      |mixedTimeFreshExactStatistic prior s (Real.exp (3 * h)) a z cache q -
        mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1|} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-p)) := by
  let B := mixedTimeSourceBudget h p c0 C0 rate D Lcov
  have hB : 0 < B := by
    have hC0 : 0 ≤ C0 := by nlinarith
    dsimp [B, mixedTimeSourceBudget]
    positivity
  have hbad : MeasurableSet {q : H × (E × E) | Real.exp 1 * B <
      |mixedTimeFreshExactStatistic prior s (Real.exp (3 * h)) a z cache q -
        mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1|} := by
    have hmerr : Measurable (fun q : H × (E × E) =>
      mixedTimeFreshExactStatistic prior s (Real.exp (3 * h)) a z cache q -
        mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1) :=
      (measurable_mixedTimeFreshExactStatistic prior s _ a z cache hz hc).sub
        ((measurable_mixedTimeHistoryJeffreys prior s _ (Real.exp_pos _) z cache hz hc).comp measurable_fst)
    exact measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using hmerr.norm)
  rw [Measure.prod_apply hbad]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (Real.exp (-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm] with history hm'
      have hactual := exactMixedTimeStatistic_source_memLp_bound prior s (z history) (cache history)
        h a p c0 C0 rate D Lcov hh hupper ha hp hc0 hD hrate hK0 hL hLD hm' hprec
      have ht := Oracle.real_order_norm_tail ((γ).prod γ)
        (fun g => exactMixedTimeStatistic prior s (z history) (cache history) (Real.exp (3 * h)) a g -
          mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache history)
        p B (Real.exp 1) (by linarith) hB (Real.exp_pos _) hactual.2
      simpa only [Real.norm_eq_abs, mixedTimeFreshExactStatistic, Set.preimage, Set.mem_ofPred_eq,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos 1), ← Real.exp_mul, one_mul] using ht
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _


omit [MeasurableSpace H] in
/-- The score comparison retains the exact same fresh maps and computed cache. -/
theorem mixedTimeFreshStatisticError_eq_sub (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (z cache : H → E) (q : H × (E × E)) :
    mixedTimeFreshStatisticError prior field s v a z cache q =
      mixedTimeFreshApproximateStatistic field s v a z cache q -
        mixedTimeFreshExactStatistic prior s v a z cache q := rfl

/-- Actual approximate-statistic accuracy from original posterior and pre-draw law premises. -/
theorem mixedTimeFreshApproximateStatistic_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s h a Lret cRet Cnom traceBudget Bδ ε : ℝ)
    (p c0 C0 rate D Lcov : ℝ)
  (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ history ∂μ, ‖mixedTimePreShift prior s (Real.exp (3 * h)) a z cache barX j history‖ ^ 2 ≤ cRet / Lret)
  (htrace : ∀ j, ∀ᵐ history ∂μ, (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)) (barX j history)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)))
  (hmargin : ∀ j, ∀ᵐ history ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX (Real.exp (3 * h)) j) history‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a)) ≤ ε ^ 2)
    (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0 : 1 ≤ C0 * D) (hLcov : 1 ≤ Lcov) (hLD : Lcov ≤ D)
    (hm : ∀ᵐ history ∂μ, ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s (z history) (cache history) w c0 C0 D Lcov)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2) :
    (μ.prod ((γ).prod γ)) {q | Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2 <
      |mixedTimeFreshApproximateStatistic field s (Real.exp (3 * h)) a z cache q -
        mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1|} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-p)) +
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
      ENNReal.ofReal (288 * (Cnom * Real.exp (1 + cRet / (2 * Lret) + traceBudget / 2)) *
        (1 + Bδ) * h ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  let S := mixedTimeFreshExactStatistic prior s (Real.exp (3 * h)) a z cache
  let Shat := mixedTimeFreshApproximateStatistic field s (Real.exp (3 * h)) a z cache
  let J : H × (E × E) → ℝ := fun q => mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1
  let B := mixedTimeSourceBudget h p c0 C0 rate D Lcov
  have hstat := mixedTimeFreshExactStatistic_probability_le μ prior s h a p c0 C0 rate D Lcov
    hh hupper ha hp hc0 hD hrate hK0 hLcov hLD z cache hz hc hm hprec
  have hscore := mixedTimeFreshStatisticError_exp_probability_le μ prior field s h a Lret cRet Cnom traceBudget Bδ ε
    hh hupper ha hLret hcRet hCnom hT hB z cache barX hz hc hb hsmall htrace hnom hmargin he hL2 herror θ L2 hθ hL2pos
  simp_rw [mixedTimeFreshStatisticError_eq_sub] at hscore
  have hsub : {q | Real.exp 1 * B + θ / L2 < |Shat q - J q|} ⊆
      {q | Real.exp 1 * B < |S q - J q|} ∪ {q | θ / L2 < |Shat q - S q|} := by
    intro q hq
    change Real.exp 1 * B + θ / L2 < |Shat q - J q| at hq
    by_cases hs : Real.exp 1 * B < |S q - J q|
    · exact Or.inl hs
    · right
      by_contra hh'
      have hst : |Shat q - J q| ≤ |Shat q - S q| + |S q - J q| := by
        calc
          _ = |(Shat q - S q) + (S q - J q)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have hs' := le_of_not_gt hs
      have hh'' : |Shat q - S q| ≤ θ / L2 := le_of_not_gt hh'
      linarith only [hq, hst, hs', hh'']
  have hbound := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hstat hscore))
  simpa only [add_assoc] using hbound

/-- Both actual tolerant decisions use the same derived accuracy allowance. -/
theorem mixedTimeFreshApproximate_falseDecision_probability
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s h a Lret cRet Cnom traceBudget Bδ ε : ℝ)
    (p c0 C0 rate D Lcov : ℝ)
  (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ history ∂μ, ‖mixedTimePreShift prior s (Real.exp (3 * h)) a z cache barX j history‖ ^ 2 ≤ cRet / Lret)
  (htrace : ∀ j, ∀ᵐ history ∂μ, (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)) (barX j history)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)))
  (hmargin : ∀ j, ∀ᵐ history ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX (Real.exp (3 * h)) j) history‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a)) ≤ ε ^ 2)
    (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0 : 1 ≤ C0 * D) (hLcov : 1 ≤ Lcov) (hLD : Lcov ≤ D)
    (hm : ∀ᵐ history ∂μ, ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s (z history) (cache history) w c0 C0 D Lcov)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2)
    (κ ell cTest CTest : ℝ) (_hell : 0 ≤ ell)
    (hs : κ * ell + (Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2) ≤ CTest * ell)
    (hcomplete : cTest * ell + (Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2) ≤ κ * ell) :
    (μ.prod ((γ).prod γ)) (falseDecision
      (mixedTimeFreshApproximateStatistic field s (Real.exp (3 * h)) a z cache)
      (fun q => mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1) κ ell cTest CTest) ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-p)) +
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
      ENNReal.ofReal (288 * (Cnom * Real.exp (1 + cRet / (2 * Lret) + traceBudget / 2)) *
        (1 + Bδ) * h ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  have hactual := mixedTimeFreshApproximateStatistic_probability_le μ prior field s h a Lret cRet Cnom traceBudget Bδ ε
    p c0 C0 rate D Lcov hh hupper ha hLret hcRet hCnom hT hB z cache barX hz hc hb
    hsmall htrace hnom hmargin he hL2 herror hp hc0 hD hrate hK0 hLcov hLD hm hprec θ L2 hθ hL2pos
  exact (measure_falseDecision_le_statisticError (μ.prod ((γ).prod γ))
    (mixedTimeFreshApproximateStatistic field s (Real.exp (3 * h)) a z cache)
    (fun q => mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1) κ ell cTest CTest
    (Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2) hs hcomplete).trans hactual

/-- Source tolerance 1/L2 retains its explicit positivity guard. -/
theorem mixedTimeFreshApproximate_falseDecision_inverse_tolerance_probability
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s h a Lret cRet Cnom traceBudget Bδ ε : ℝ)
    (p c0 C0 rate D Lcov : ℝ)
  (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ history ∂μ, ‖mixedTimePreShift prior s (Real.exp (3 * h)) a z cache barX j history‖ ^ 2 ≤ cRet / Lret)
  (htrace : ∀ j, ∀ᵐ history ∂μ, (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)) (barX j history)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)))
  (hmargin : ∀ j, ∀ᵐ history ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX (Real.exp (3 * h)) j) history‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a)) ≤ ε ^ 2)
    (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0 : 1 ≤ C0 * D) (hLcov : 1 ≤ Lcov) (hLD : Lcov ≤ D)
    (hm : ∀ᵐ history ∂μ, ∀ w : ℝ, w = 1 ∨ w = Real.exp (3 * h) →
      mixedTimeMomentConditions prior s (z history) (cache history) w c0 C0 D Lcov)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2)
    (κ cTest CTest : ℝ)
    (hs : κ * (1 / L2) + (Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2) ≤ CTest * (1 / L2))
    (hcomplete : cTest * (1 / L2) + (Real.exp 1 * mixedTimeSourceBudget h p c0 C0 rate D Lcov + θ / L2) ≤ κ * (1 / L2)) :
    (μ.prod ((γ).prod γ)) (falseDecision
      (mixedTimeFreshApproximateStatistic field s (Real.exp (3 * h)) a z cache)
      (fun q => mixedTimeHistoryJeffreys prior s (Real.exp (3 * h)) z cache q.1) κ (1 / L2) cTest CTest) ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-p)) +
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
      ENNReal.ofReal (288 * (Cnom * Real.exp (1 + cRet / (2 * Lret) + traceBudget / 2)) *
        (1 + Bδ) * h ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  exact mixedTimeFreshApproximate_falseDecision_probability μ prior field s h a Lret cRet Cnom traceBudget Bδ ε
    p c0 C0 rate D Lcov hh hupper ha hLret hcRet hCnom hT hB z cache barX hz hc hb
    hsmall htrace hnom hmargin he hL2 herror hp hc0 hD hrate hK0 hLcov hLD hm hprec θ L2 hθ hL2pos
    κ (1 / L2) cTest CTest (by positivity) hs hcomplete

end SqrtDiffusion.Tests
