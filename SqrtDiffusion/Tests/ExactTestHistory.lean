import SqrtDiffusion.Tests.ExactTestHistoryMeasurability

/-! # Exact test probabilities on finite unnormalized pre-draw histories

All times and nominal data are measurable earlier-history functions. The actual
current Gaussian array has its original independent product law. These are test
primitives for a later chronological sampler, not a construction of that sampler.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γN" N => Measure.pi (fun _ : Fin N => stdGaussian E)

def exactMomentHistoryJointBad (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (δ : H → ℝ) (N : ℕ) : Set (H × (Fin N → E)) :=
  {q | q.2 ∈ exactMomentJointBad prior (s q.1) (v q.1) (z q.1) (x q.1) (δ q.1) N}

def exactMomentHistoryFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (δ L : H → ℝ) (N : ℕ) : Set (H × (Fin N → E)) :=
  {q | q.2 ∈ falseDecision
    (fun gs => (exactMomentTestRun prior (s q.1) (v q.1) (z q.1) (x q.1) (δ q.1) N gs).momentStatistic)
    (fun _ => Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior (s q.1) (v q.1) (z q.1) (x q.1))))
    1 (L q.1) (1 / 4) 3}

lemma measurableSet_exactMomentHistoryJointBad (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (δ : H → ℝ) (N : ℕ)
    (hs : Measurable s) (hv : Measurable v) (hz : Measurable z) (hx : Measurable x) (hδ : Measurable δ) :
    MeasurableSet (exactMomentHistoryJointBad prior s v z x δ N) :=
  measurableSet_historyExactMomentJointBad prior _ _ _ _ _ N Prod.snd
    (hs.comp measurable_fst) (hv.comp measurable_fst) (hδ.comp measurable_fst)
    (hz.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

lemma measurableSet_exactMomentHistoryFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (δ L : H → ℝ) (N : ℕ)
    (hs : Measurable s) (hv : Measurable v) (hz : Measurable z) (hx : Measurable x)
    (hδ : Measurable δ) (hL : Measurable L) :
    MeasurableSet (exactMomentHistoryFalseDecision prior s v z x δ L N) :=
  measurableSet_historyExactMomentFalseDecision prior _ _ _ _ _ _ N Prod.snd
    (hs.comp measurable_fst) (hv.comp measurable_fst) (hδ.comp measurable_fst) (hL.comp measurable_fst)
    (hz.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

/-- Actual joint norm and stored trace accuracy under the same original array. -/
theorem exactMomentHistoryJointBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s v : H → ℝ) (z x : H → E) (δ : H → ℝ) (N : ℕ) (hN : 0 < N)
    (hs : Measurable s) (hv : Measurable v) (hz : Measurable z) (hx : Measurable x) (hδ : Measurable δ)
    (hvlo : ∀ᵐ h ∂μ, 1 ≤ v h) (hvhi : ∀ᵐ h ∂μ, v h ≤ 2)
    (hδpos : ∀ᵐ h ∂μ, 0 < δ h) (hδone : ∀ᵐ h ∂μ, δ h ≤ 1) :
    (μ.prod (γN N)) (exactMomentHistoryJointBad prior s v z x δ N) ≤
      μ univ * ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_exactMomentHistoryJointBad prior s v z x δ N hs hv hz hx hδ)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hvlo, hvhi, hδpos, hδone] with h hl hu hdp hdo
      exact exactMoment_joint_accuracy_probability_le prior hprior hm (s h) (v h) hl hu (z h) (x h) (δ h) hdp hdo N hN
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

omit [MeasurableSpace H] in
/-- The actual same-event pointwise moment decision implication. -/
theorem exactMomentHistory_decisions_of_not_bad (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : H → ℝ) (z x : H → E) (δ L : H → ℝ) (N : ℕ) (q : H × (Fin N → E))
    (hδ : 0 < δ q.1) (hδL : δ q.1 ≤ L q.1)
    (hgood : q ∉ exactMomentHistoryJointBad prior s v z x δ N) :
    ((exactMomentTestRun prior (s q.1) (v q.1) (z q.1) (x q.1) (δ q.1) N q.2).momentStatistic ≤ L q.1 →
      Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior (s q.1) (v q.1) (z q.1) (x q.1))) ≤ 3 * L q.1) ∧
    (Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior (s q.1) (v q.1) (z q.1) (x q.1))) ≤ L q.1 / 4 →
      (exactMomentTestRun prior (s q.1) (v q.1) (z q.1) (x q.1) (δ q.1) N q.2).momentStatistic ≤ L q.1) :=
  exactMoment_soundness_completeness_of_not_bad prior (s q.1) (v q.1) (z q.1) (x q.1) (δ q.1) (L q.1) hδ hδL N q.2 hgood

/-- Uniform original moment false-decision bound at measurable history tolerances. -/
theorem exactMomentHistoryFalseDecision_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s v : H → ℝ) (z x : H → E) (δ L : H → ℝ) (N : ℕ) (hN : 0 < N)
    (hs : Measurable s) (hv : Measurable v) (hz : Measurable z) (hx : Measurable x)
    (hδ : Measurable δ) (hL : Measurable L)
    (hvlo : ∀ᵐ h ∂μ, 1 ≤ v h) (hvhi : ∀ᵐ h ∂μ, v h ≤ 2)
    (hδpos : ∀ᵐ h ∂μ, 0 < δ h) (hδone : ∀ᵐ h ∂μ, δ h ≤ 1) (hδL : ∀ᵐ h ∂μ, δ h ≤ L h) :
    (μ.prod (γN N)) (exactMomentHistoryFalseDecision prior s v z x δ L N) ≤
      μ univ * ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_exactMomentHistoryFalseDecision prior s v z x δ L N hs hv hz hx hδ hL)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hvlo, hvhi, hδpos, hδone, hδL] with h hl hu hdp hdo hdl
      exact exactMoment_falseDecision_probability_le prior hprior hm (s h) (v h) hl hu (z h) (x h) (δ h) (L h) hdp hdo hdl N hN
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

def exactMixedTimeHistoryOrderedFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s : H → ℝ) (z : H → E) (h δ L ell : H → ℝ) (N : ℕ) :
    Set (H × ((Fin N → E) × (Fin N → E))) :=
  {q | q.2 ∈ exactMixedTimeOrderedFalseDecision prior (s q.1) (z q.1) (Real.exp (3 * h q.1))
    (δ q.1) (L q.1) (ell q.1) N}

lemma measurableSet_exactMixedTimeHistoryOrderedFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s : H → ℝ) (z : H → E) (h δ L ell : H → ℝ) (N : ℕ)
    (hs : Measurable s) (hz : Measurable z) (hh : Measurable h) (hδ : Measurable δ)
    (hL : Measurable L) (hell : Measurable ell) :
    MeasurableSet (exactMixedTimeHistoryOrderedFalseDecision prior s z h δ L ell N) := by
  exact measurableSet_historyExactMixedTimeOrderedFalseDecision prior _ _ _ _ _ _ N Prod.snd
    (hs.comp measurable_fst) ((hh.comp measurable_fst).const_mul 3).exp
    (hδ.comp measurable_fst) (hL.comp measurable_fst) (hell.comp measurable_fst)
    (hz.comp measurable_fst) measurable_snd (fun _ => Real.exp_pos _)

/-- Original ordered two-test probability: no current acceptance-conditioned law. -/
theorem exactMixedTimeHistoryOrderedFalseDecision_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s : H → ℝ) (z : H → E) (h δ L ell : H → ℝ) (N : ℕ) (hN : 0 < N)
    (hs : Measurable s) (hz : Measurable z) (hh : Measurable h) (hδ : Measurable δ)
    (hL : Measurable L) (hell : Measurable ell)
    (hhpos : ∀ᵐ k ∂μ, 0 ≤ h k) (hupper : ∀ᵐ k ∂μ, 3 * h k ≤ Real.log 2)
    (hδpos : ∀ᵐ k ∂μ, 0 < δ k) (hδone : ∀ᵐ k ∂μ, δ k ≤ 1)
    (hδL : ∀ᵐ k ∂μ, δ k ≤ L k) (hellpos : ∀ᵐ k ∂μ, 0 < ell k)
    (hmargin : ∀ᵐ k ∂μ, 220 * h k * L k ≤ ell k / 2) :
    (μ.prod ((γN N).prod (γN N))) (exactMixedTimeHistoryOrderedFalseDecision prior s z h δ L ell N) ≤
      μ univ * ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_exactMixedTimeHistoryOrderedFalseDecision prior s z h δ L ell N hs hz hh hδ hL hell)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hhpos, hupper, hδpos, hδone, hδL, hellpos, hmargin] with k hp hu hd hdo hdl he hmar
      exact exactMixedTimeOrderedFalseDecision_probability_le prior hprior hm (s k) (z k) (h k) (δ k) (L k) (ell k)
        hp hu hd hdo hdl he hmar N hN
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- Direct formulas discharge the margins; original step-range guards remain a.e. -/
theorem exactMixedTimeHistoryOrderedFalseDecision_direct_schedule (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s : H → ℝ) (z : H → E) (h L L2 : H → ℝ) (N : ℕ) (hN : 0 < N)
    (hs : Measurable s) (hz : Measurable z) (hh : Measurable h) (hL : Measurable L) (hL2 : Measurable L2)
    (hhpos : ∀ᵐ k ∂μ, 0 ≤ h k) (hupper : ∀ᵐ k ∂μ, 3 * h k ≤ Real.log 2)
    (hL2pos : ∀ᵐ k ∂μ, 0 < L2 k) (hlarge : ∀ᵐ k ∂μ, 440 ≤ (L2 k) ^ 3)
    (hδL : ∀ᵐ k ∂μ, 1 / (L2 k) ^ 2 ≤ L k)
    (hschedule : ∀ᵐ k ∂μ, h k * L k = 1 / (L2 k) ^ 4) :
    (μ.prod ((γN N).prod (γN N))) (exactMixedTimeHistoryOrderedFalseDecision prior s z h
      (fun k => 1 / (L2 k) ^ 2) L (fun k => (L2 k)⁻¹) N) ≤
      μ univ * ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) := by
  rw [Measure.prod_apply (measurableSet_exactMixedTimeHistoryOrderedFalseDecision prior s z h
    (fun k => 1 / (L2 k) ^ 2) L (fun k => (L2 k)⁻¹) N hs hz hh
    (measurable_const.div (hL2.pow_const 2)) hL hL2.inv)]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hhpos, hupper, hL2pos, hlarge, hδL, hschedule] with k hp hu hl hla hd hsch
      exact exactMixedTimeOrderedFalseDecision_direct_schedule prior hprior hm (s k) (z k) (h k) (L k) (L2 k)
        hp hu hl hla hd hsch N hN
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

omit [MeasurableSpace H] in
/-- Original ordered decisions from both actual joint accuracy events and moment acceptance. -/
theorem exactMixedTimeHistory_decisions_of_joint_good (prior : Measure E) [IsProbabilityMeasure prior]
    (s : H → ℝ) (z : H → E) (h δ L ell : H → ℝ) (N : ℕ)
    (q : H × ((Fin N → E) × (Fin N → E)))
    (hh : 0 ≤ h q.1) (hupper : 3 * h q.1 ≤ Real.log 2) (hδ : 0 < δ q.1)
    (hδL : δ q.1 ≤ L q.1) (hell : 0 < ell q.1) (hmargin : 220 * h q.1 * L q.1 ≤ ell q.1 / 2)
    (hg0 : q.2.1 ∉ exactMomentJointBad prior (s q.1) 1 (z q.1) (z q.1) (δ q.1) N)
    (hg1 : q.2.2 ∉ exactMomentJointBad prior (s q.1) (Real.exp (3 * h q.1)) (z q.1)
      (cachedEulerPoint (z q.1) (Channel.posteriorMean prior (s q.1) (z q.1)) (Real.exp (3 * h q.1))) (δ q.1) N)
    (hS0 : (exactMixedTimeBaselineRun prior (s q.1) (z q.1) (δ q.1) N q.2.1).momentStatistic ≤ L q.1)
    (hS1 : (exactMixedTimeLookaheadRun prior (s q.1) (z q.1) (Real.exp (3 * h q.1)) (δ q.1) N q.2.2).momentStatistic ≤ L q.1) :
    (exactMixedTimeStoredStatistic prior (s q.1) (z q.1) (Real.exp (3 * h q.1)) (δ q.1) N q.2 ≤ ell q.1 →
      exactMixedTimeJeffreys prior (s q.1) (z q.1) (Real.exp (3 * h q.1)) ≤ 2 * ell q.1) ∧
    (exactMixedTimeJeffreys prior (s q.1) (z q.1) (Real.exp (3 * h q.1)) ≤ ell q.1 / 2 →
      exactMixedTimeStoredStatistic prior (s q.1) (z q.1) (Real.exp (3 * h q.1)) (δ q.1) N q.2 ≤ ell q.1) :=
  exactMixedTimeStored_decisions_of_joint_good prior (s q.1) (z q.1) (h q.1) (δ q.1) (L q.1) (ell q.1)
    hh hupper hδ hδL hell hmargin N q.2.1 q.2.2 hg0 hg1 hS0 hS1

end SqrtDiffusion.Tests
