import SqrtDiffusion.Tests.ExactMixedTimeAccuracy
import SqrtDiffusion.Channel.MomentDomination

/-! # Actual exact-test runs with measurable pre-draw parameters

Time, scale, nominal points and tolerances may all depend on earlier history.
The current probe array remains explicit, including its common finite-difference
step and the stored trace estimate computed from these same probes.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

lemma measurable_historyPosteriorMean (prior : Measure E) [IsProbabilityMeasure prior]
    (u : H → ℝ) (x : H → E) (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun h => Channel.posteriorMean prior (u h) (x h)) :=
  (Channel.measurable_posteriorMean prior).comp (hu.prodMk hx)

lemma measurable_historyChannelCovarianceEntry (prior : Measure E) [IsProbabilityMeasure prior]
    (u : H → ℝ) (x : H → E) (hu : Measurable u) (hx : Measurable x) (i j : ι) :
    Measurable (fun h => Posterior.channelCovarianceMatrix prior (u h) (x h) i j) := by
  have hC := (Channel.measurable_posteriorCovariance prior).comp (hu.prodMk hx)
  unfold Posterior.channelCovarianceMatrix
  exact (show Continuous (fun C : E →L[ℝ] E =>
    ⟪C (EuclideanSpace.basisFun ι ℝ i), EuclideanSpace.basisFun ι ℝ j⟫) from by fun_prop).measurable.comp hC

lemma measurable_historyTestedMeanOffset (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (hs : Measurable s) (hv : Measurable v)
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun h => testedMeanOffset prior (s h) (v h) (z h) (x h)) := by
  have hmean := measurable_historyPosteriorMean prior _ x (hs.add hv.log) hx
  have hcache := measurable_historyPosteriorMean prior s z hs hz
  exact (hv.inv.smul hmean).sub hcache

lemma measurable_historyTestedSecondMomentEntry (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (hs : Measurable s) (hv : Measurable v)
    (hz : Measurable z) (hx : Measurable x) (i j : ι) :
    Measurable (fun h => testedSecondMomentMatrix prior (s h) (v h) (z h) (x h) i j) := by
  have hC := measurable_historyChannelCovarianceEntry prior _ x (hs.add hv.log) hx i j
  have hm := measurable_historyTestedMeanOffset prior s v z x hs hv hz hx
  change Measurable (fun h => (v h)⁻¹ ^ 2 * Posterior.channelCovarianceMatrix prior
    (s h + Real.log (v h)) (x h) i j +
    testedMeanOffset prior (s h) (v h) (z h) (x h) i * testedMeanOffset prior (s h) (v h) (z h) (x h) j)
  exact ((hv.inv.pow_const 2).mul hC).add
    (((PiLp.continuous_apply 2 _ i).measurable.comp hm).mul ((PiLp.continuous_apply 2 _ j).measurable.comp hm))

lemma measurable_historyTestedFrobeniusSq (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (hs : Measurable s) (hv : Measurable v)
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun h => Posterior.frobeniusSq (testedSecondMomentMatrix prior (s h) (v h) (z h) (x h))) := by
  unfold Posterior.frobeniusSq
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    (measurable_historyTestedSecondMomentEntry prior s v z x hs hv hz hx i j).pow_const 2))

lemma measurable_historyTestedTrace (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (hs : Measurable s) (hv : Measurable v)
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun h => Matrix.trace (testedSecondMomentMatrix prior (s h) (v h) (z h) (x h))) := by
  change Measurable (fun h => ∑ i, testedSecondMomentMatrix prior (s h) (v h) (z h) (x h) i i)
  exact Finset.measurable_sum _ (fun i _ => measurable_historyTestedSecondMomentEntry prior s v z x hs hv hz hx i i)

lemma measurable_historyExactProbeCommonStep (u δ : H → ℝ) (x : H → E)
    (N : ℕ) (gs : H → Fin N → E) (hu : Measurable u) (hδ : Measurable δ)
    (hx : Measurable x) (hg : Measurable gs) :
    Measurable (fun h => exactProbeCommonStep (u h) (x h) (δ h) N (gs h)) := by
  have hmax := ((measurable_exactProbeNormMax (ι := ι) N).comp hg).coe_nnreal_real
  unfold exactProbeCommonStep finiteDifferenceRadius
  fun_prop

/-- Generic fields require joint time-point measurability, since time is random here. -/
lemma measurable_historyRunExactMomentCached_probe (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u v δ : H → ℝ) (x cache nominal : H → E)
    (N : ℕ) (gs : H → Fin N → E) (hu : Measurable u) (hv : Measurable v) (hδ : Measurable δ)
    (hx : Measurable x) (hc : Measurable cache) (hn : Measurable nominal) (hg : Measurable gs) (i : Fin N) :
    Measurable (fun h => (runExactMomentCached field (u h) (v h) (x h) (cache h) (nominal h) (δ h) N (gs h)).probes i) := by
  have hstep := measurable_historyExactProbeCommonStep u δ x N gs hu hδ hx hg
  have hgi := (measurable_pi_apply i).comp hg
  have hpoint : Measurable (fun h => x h + exactProbeCommonStep (u h) (x h) (δ h) N (gs h) • gs h i) := hx.add (hstep.smul hgi)
  have hfield := hf.comp (hu.prodMk hpoint)
  have hζ := (hv.inv.smul hn).sub hc
  have hinner : Measurable (fun h => ⟪(v h)⁻¹ • nominal h - cache h, gs h i⟫) := hζ.inner hgi
  dsimp [runExactMomentCached]
  exact ((hv.inv.pow_const 2).smul (hstep.inv.smul (hfield.sub hn))).add
    (hinner.smul hζ)

lemma measurable_historyRunExactMomentCached_statistics (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u v δ : H → ℝ) (x cache nominal : H → E)
    (N : ℕ) (gs : H → Fin N → E) (hu : Measurable u) (hv : Measurable v) (hδ : Measurable δ)
    (hx : Measurable x) (hc : Measurable cache) (hn : Measurable nominal) (hg : Measurable gs) :
    Measurable (fun h => (runExactMomentCached field (u h) (v h) (x h) (cache h) (nominal h) (δ h) N (gs h)).momentStatistic) ∧
    Measurable (fun h => (runExactMomentCached field (u h) (v h) (x h) (cache h) (nominal h) (δ h) N (gs h)).traceEstimate) := by
  have hprobe (i : Fin N) := measurable_historyRunExactMomentCached_probe field hf u v δ x cache nominal N gs hu hv hδ hx hc hn hg i
  constructor
  · change Measurable (fun h => Real.sqrt ((N : ℝ)⁻¹ * ∑ i,
      ‖(runExactMomentCached field (u h) (v h) (x h) (cache h) (nominal h) (δ h) N (gs h)).probes i‖ ^ 2))
    exact ((Finset.measurable_sum _ (fun i _ => (hprobe i).norm.pow_const 2)).const_mul _).sqrt
  · change Measurable (fun h => (N : ℝ)⁻¹ * ∑ i, ⟪gs h i,
      (runExactMomentCached field (u h) (v h) (x h) (cache h) (nominal h) (δ h) N (gs h)).probes i⟫)
    exact (Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hg).inner (hprobe i))).const_mul _

/-- Literal actual exact run, including variable times and a common array-dependent step. -/
lemma measurable_historyExactMomentRun_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ : H → ℝ) (z x : H → E) (N : ℕ) (gs : H → Fin N → E)
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ)
    (hz : Measurable z) (hx : Measurable x) (hg : Measurable gs) :
    Measurable (fun h => (exactMomentTestRun prior (s h) (v h) (z h) (x h) (δ h) N (gs h)).momentStatistic) ∧
    Measurable (fun h => (exactMomentTestRun prior (s h) (v h) (z h) (x h) (δ h) N (gs h)).traceEstimate) := by
  exact measurable_historyRunExactMomentCached_statistics (Channel.posteriorMean prior)
    (Channel.measurable_posteriorMean prior) _ v δ x _ _ N gs (hs.add hv.log) hv hδ hx
    (measurable_historyPosteriorMean prior s z hs hz)
    (measurable_historyPosteriorMean prior _ x (hs.add hv.log) hx) hg

lemma measurableSet_historyExactMomentJointBad (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ : H → ℝ) (z x : H → E) (N : ℕ) (gs : H → Fin N → E)
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ)
    (hz : Measurable z) (hx : Measurable x) (hg : Measurable gs) :
    MeasurableSet {h | gs h ∈ exactMomentJointBad prior (s h) (v h) (z h) (x h) (δ h) N} := by
  have hrun := measurable_historyExactMomentRun_statistics prior s v δ z x N gs hs hv hδ hz hx hg
  have hF := (measurable_historyTestedFrobeniusSq prior s v z x hs hv hz hx).sqrt
  have htr := measurable_historyTestedTrace prior s v z x hs hv hz hx
  exact (measurableSet_lt hrun.1 ((hF.div_const 2).sub (hδ.div_const 200))).union
    ((measurableSet_lt ((hF.const_mul 2).add (hδ.div_const 200)) hrun.1).union
      (measurableSet_lt ((hF.const_mul 4).add (hδ.div_const 200)) ((hrun.2.sub htr).norm)))

lemma measurableSet_historyExactMomentFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ L : H → ℝ) (z x : H → E) (N : ℕ) (gs : H → Fin N → E)
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ) (hL : Measurable L)
    (hz : Measurable z) (hx : Measurable x) (hg : Measurable gs) :
    MeasurableSet {h | gs h ∈ falseDecision
      (fun g => (exactMomentTestRun prior (s h) (v h) (z h) (x h) (δ h) N g).momentStatistic)
      (fun _ => Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior (s h) (v h) (z h) (x h))))
      1 (L h) (1 / 4) 3} := by
  have hS := (measurable_historyExactMomentRun_statistics prior s v δ z x N gs hs hv hδ hz hx hg).1
  have hF := (measurable_historyTestedFrobeniusSq prior s v z x hs hv hz hx).sqrt
  exact ((measurableSet_le hS (hL.const_mul 1)).inter (measurableSet_lt (hL.const_mul 3) hF)).union
    ((measurableSet_lt (hL.const_mul 1) hS).inter (measurableSet_le hF (hL.const_mul (1 / 4))))

lemma measurable_historyExactMixedTimeBaseline_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s δ : H → ℝ) (z : H → E) (N : ℕ) (gs : H → Fin N → E)
    (hs : Measurable s) (hδ : Measurable δ) (hz : Measurable z) (hg : Measurable gs) :
    Measurable (fun h => (exactMixedTimeBaselineRun prior (s h) (z h) (δ h) N (gs h)).momentStatistic) ∧
    Measurable (fun h => (exactMixedTimeBaselineRun prior (s h) (z h) (δ h) N (gs h)).traceEstimate) := by
  have hm := measurable_historyPosteriorMean prior s z hs hz
  exact measurable_historyRunExactMomentCached_statistics (Channel.posteriorMean prior)
    (Channel.measurable_posteriorMean prior) s (fun _ => 1) δ z _ _ N gs hs measurable_const hδ hz hm hm hg

lemma measurable_historyExactEulerPoint (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z : H → E) (hs : Measurable s) (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun h => cachedEulerPoint (z h) (Channel.posteriorMean prior (s h) (z h)) (v h)) := by
  have hm := measurable_historyPosteriorMean prior s z hs hz
  exact hz.add ((hv.sub measurable_const).smul hm)

lemma measurable_historyExactMixedTimeLookahead_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ : H → ℝ) (z : H → E) (N : ℕ) (gs : H → Fin N → E)
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ) (hz : Measurable z) (hg : Measurable gs) :
    Measurable (fun h => (exactMixedTimeLookaheadRun prior (s h) (z h) (v h) (δ h) N (gs h)).momentStatistic) ∧
    Measurable (fun h => (exactMixedTimeLookaheadRun prior (s h) (z h) (v h) (δ h) N (gs h)).traceEstimate) := by
  exact measurable_historyExactMomentRun_statistics prior s v δ z _ N gs hs hv hδ hz
    (measurable_historyExactEulerPoint prior s v z hs hv hz) hg

/-- The trace is reused from exactly the two actual moment runs. -/
lemma measurable_historyExactMixedTimeStoredStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ : H → ℝ) (z : H → E) (N : ℕ) (gs : H → (Fin N → E) × (Fin N → E))
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ) (hz : Measurable z) (hg : Measurable gs) :
    Measurable (fun h => exactMixedTimeStoredStatistic prior (s h) (z h) (v h) (δ h) N (gs h)) := by
  have h0 := (measurable_historyExactMixedTimeBaseline_statistics prior s δ z N _ hs hδ hz hg.fst).2
  have h1 := (measurable_historyExactMixedTimeLookahead_statistics prior s v δ z N _ hs hv hδ hz hg.snd).2
  have hx := measurable_historyExactEulerPoint prior s v z hs hv hz
  have hcache := measurable_historyPosteriorMean prior s z hs hz
  have hoffset := measurable_historyTestedMeanOffset prior s v z _ hs hv hz hx
  change Measurable (fun h => (v h - 1) * ⟪z h - Channel.posteriorMean prior (s h) (z h),
    testedMeanOffset prior (s h) (v h) (z h) (cachedEulerPoint (z h) (Channel.posteriorMean prior (s h) (z h)) (v h))⟫ -
    ((v h) ^ 2 - 1) / 2 * ((exactMixedTimeLookaheadRun prior (s h) (z h) (v h) (δ h) N (gs h).2).traceEstimate -
      (exactMixedTimeBaselineRun prior (s h) (z h) (δ h) N (gs h).1).traceEstimate))
  exact ((hv.sub measurable_const).mul ((hz.sub hcache).inner hoffset)).sub
    (((hv.pow_const 2).sub measurable_const).div_const 2 |>.mul (h1.sub h0))

/-- Positivity is used for the proved actual Jeffreys/trace identity. -/
lemma measurable_historyExactMixedTimeJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z : H → E) (hs : Measurable s) (hv : Measurable v) (hz : Measurable z)
    (hvpos : ∀ h, 0 < v h) :
    Measurable (fun h => exactMixedTimeJeffreys prior (s h) (z h) (v h)) := by
  simp_rw [exactMixedTimeJeffreys_eq_traceStatistic prior _ _ _ (hvpos _)]
  have hx := measurable_historyExactEulerPoint prior s v z hs hv hz
  have hcache := measurable_historyPosteriorMean prior s z hs hz
  have hoffset := measurable_historyTestedMeanOffset prior s v z _ hs hv hz hx
  have htr0 := measurable_historyTestedTrace prior s (fun _ => 1) z z hs measurable_const hz hz
  have htr1 := measurable_historyTestedTrace prior s v z _ hs hv hz hx
  unfold exactMixedTimeTraceStatistic
  exact ((hv.sub measurable_const).mul ((hz.sub hcache).inner hoffset)).sub
    (((hv.pow_const 2).sub measurable_const).div_const 2 |>.mul (htr1.sub htr0))

/-- This is the original ordered event, including both moment frontiers and acceptance gates. -/
lemma measurableSet_historyExactMixedTimeOrderedFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ L ell : H → ℝ) (z : H → E) (N : ℕ) (gs : H → (Fin N → E) × (Fin N → E))
    (hs : Measurable s) (hv : Measurable v) (hδ : Measurable δ) (hL : Measurable L)
    (hell : Measurable ell) (hz : Measurable z) (hg : Measurable gs) (hvpos : ∀ h, 0 < v h) :
    MeasurableSet {h | gs h ∈ exactMixedTimeOrderedFalseDecision prior (s h) (z h) (v h) (δ h) (L h) (ell h) N} := by
  have h0 := (measurable_historyExactMixedTimeBaseline_statistics prior s δ z N _ hs hδ hz hg.fst).1
  have h1 := (measurable_historyExactMixedTimeLookahead_statistics prior s v δ z N _ hs hv hδ hz hg.snd).1
  have hF0 := (measurable_historyTestedFrobeniusSq prior s (fun _ => 1) z z hs measurable_const hz hz).sqrt
  have hx := measurable_historyExactEulerPoint prior s v z hs hv hz
  have hF1 := (measurable_historyTestedFrobeniusSq prior s v z _ hs hv hz hx).sqrt
  have hstat := measurable_historyExactMixedTimeStoredStatistic prior s v δ z N gs hs hv hδ hz hg
  have hJ := measurable_historyExactMixedTimeJeffreys prior s v z hs hv hz hvpos
  exact ((((measurableSet_le h0 (hL.const_mul 1)).inter (measurableSet_lt (hL.const_mul 3) hF0)).union
    ((measurableSet_lt (hL.const_mul 1) h0).inter (measurableSet_le hF0 (hL.const_mul (1 / 4))))).union
    (((measurableSet_le h1 (hL.const_mul 1)).inter (measurableSet_lt (hL.const_mul 3) hF1)).union
      ((measurableSet_lt (hL.const_mul 1) h1).inter (measurableSet_le hF1 (hL.const_mul (1 / 4)))))).union
    (((measurableSet_le h0 (hL.const_mul 1)).inter (measurableSet_le h1 (hL.const_mul 1))).inter
      (((measurableSet_le hstat (hell.const_mul 1)).inter (measurableSet_lt (hell.const_mul 2) hJ)).union
        ((measurableSet_lt (hell.const_mul 1) hstat).inter (measurableSet_le hJ (hell.const_mul (1 / 2))))))

end SqrtDiffusion.Tests
