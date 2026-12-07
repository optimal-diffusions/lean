import SqrtDiffusion.Diffusion.BrownianHistoryFiltration
import SqrtDiffusion.Diffusion.ReverseCutLaw
import SqrtDiffusion.Diffusion.BrownianIncrements
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # Whole-future freshness under the actual labelled Brownian history law

The literal finite-mass factorization precedes ordinary probability independence.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def futureObservation (t : Icc a b) (ω : H × VectorPath a b ι) : VectorPath t.val b ι :=
  vectorFuture t.2.1 t.2.2 ω.2

theorem measurable_futureObservation (t : Icc a b) :
    Measurable (futureObservation (H := H) (ι := ι) t) :=
  (measurable_vectorFuture t.2.1 t.2.2).comp measurable_snd

/-- Original unnormalized labels are retained; no division by their mass occurs. -/
theorem brownianHistory_factorization (hab : a≤b) (μ : Measure H) [IsFiniteMeasure μ] (t : Icc a b) :
    (μ.prod (vectorPathLaw hab ι)).map
      (fun ω => (prefixObservation t ω,futureObservation t ω))=
      (μ.prod (vectorPathLaw t.2.1 ι)).prod (vectorPathLaw t.2.2 ι) :=
  reverseBrownianHistory_cut t.2.1 t.2.2 μ

theorem brownianHistory_prefix_law (hab : a≤b) (μ : Measure H) [IsFiniteMeasure μ] (t : Icc a b) :
    (μ.prod (vectorPathLaw hab ι)).map (prefixObservation t)=μ.prod (vectorPathLaw t.2.1 ι) := by
  have hb := congrArg (Measure.map Prod.fst) (brownianHistory_factorization hab μ (ι := ι) t)
  rw [Measure.map_map measurable_fst
    ((measurable_prefixObservation t).prodMk (measurable_futureObservation t)),
    Measure.map_fst_prod,measure_univ,one_smul] at hb
  exact hb

/-- Correct retained freshness for every finite, possibly zero, history mass. -/
theorem brownianHistory_freshness (hab : a≤b) (μ : Measure H) [IsFiniteMeasure μ]
    (t : Icc a b) {A : Set (H × VectorPath a b ι)}
    (hA : MeasurableSet[brownianHistoryFiltration hab t] A)
    {C : Set (VectorPath t.val b ι)} (hC : MeasurableSet C) :
    (μ.prod (vectorPathLaw hab ι)) (A∩futureObservation t ⁻¹' C)=
      (μ.prod (vectorPathLaw hab ι)) A*vectorPathLaw t.2.2 ι C := by
  rcases hA with ⟨A',hA',he⟩
  subst A
  have hb := congrArg (fun ν => ν (A' ×ˢ C)) (brownianHistory_factorization hab μ (ι := ι) t)
  rw [Measure.map_apply ((measurable_prefixObservation t).prodMk (measurable_futureObservation t)) (hA'.prod hC),
    Measure.prod_prod] at hb
  have hp := congrArg (fun ν => ν A') (brownianHistory_prefix_law hab μ (ι := ι) t)
  rw [Measure.map_apply (measurable_prefixObservation t) hA'] at hp
  exact hb.trans (congrArg (·*vectorPathLaw t.2.2 ι C) hp.symm)

/-- The future marginal is a probability only once the original history is a probability. -/
theorem brownianHistory_future_law (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ] (t : Icc a b) :
    (μ.prod (vectorPathLaw hab ι)).map (futureObservation t)=vectorPathLaw t.2.2 ι := by
  have hb := congrArg (Measure.map Prod.snd) (brownianHistory_factorization hab μ (ι := ι) t)
  rw [Measure.map_map measurable_snd
    ((measurable_prefixObservation t).prodMk (measurable_futureObservation t)),
    Measure.map_snd_prod,measure_univ,one_smul] at hb
  exact hb

theorem indepFun_prefix_future (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ] (t : Icc a b) :
    IndepFun (prefixObservation (H := H) (ι := ι) t) (futureObservation t) (μ.prod (vectorPathLaw hab ι)) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_prefixObservation t).aemeasurable (measurable_futureObservation t).aemeasurable).2
  rw [brownianHistory_prefix_law,brownianHistory_future_law]
  exact brownianHistory_factorization hab μ t

theorem indep_history_future (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ] (t : Icc a b) :
    Indep (brownianHistoryFiltration (H := H) (ι := ι) hab t)
      (MeasurableSpace.comap (futureObservation (H := H) (ι := ι) t) inferInstance)
      (μ.prod (vectorPathLaw hab ι)) :=
  indepFun_prefix_future hab μ t

theorem indepFun_history_measurable_future (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) {X : Type*} [MeasurableSpace X] (f : H × VectorPath a b ι → X)
    (hf : Measurable[brownianHistoryFiltration hab t] f) :
    IndepFun f (futureObservation t) (μ.prod (vectorPathLaw hab ι)) := by
  exact indep_of_indep_of_le_left (indep_history_future hab μ t) hf.comap_le

def brownianCoordinateIncrement (s t : Icc a b) (i : ι) (ω : H × VectorPath a b ι) : ℝ :=
  brownianValue t ω i-brownianValue s ω i

theorem measurable_brownianCoordinateIncrement (s t : Icc a b) (i : ι) :
    Measurable (brownianCoordinateIncrement (H := H) s t i) :=
  ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp
    ((ContinuousMap.measurable_eval t).comp measurable_snd)).sub
  ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp
    ((ContinuousMap.measurable_eval s).comp measurable_snd))

theorem indepFun_history_coordinateIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) {X : Type*} [MeasurableSpace X]
    (f : H × VectorPath a b ι → X) (hf : Measurable[brownianHistoryFiltration hab s] f) :
    IndepFun f (brownianCoordinateIncrement s t i) (μ.prod (vectorPathLaw hab ι)) := by
  have he : Measurable (fun w : VectorPath s.val b ι => w ⟨t.val,hst,t.2.2⟩ i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval _)
  exact (indepFun_history_measurable_future hab μ s f hf).comp measurable_id he

theorem indep_history_coordinateIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    Indep (brownianHistoryFiltration (H := H) (ι := ι) hab s)
      (MeasurableSpace.comap (brownianCoordinateIncrement (H := H) s t i) inferInstance)
      (μ.prod (vectorPathLaw hab ι)) :=
  indepFun_history_coordinateIncrement hab μ hst i (prefixObservation s) (measurable_prefixObservation_at hab s)

private theorem coordinateIncrement_path_law (hab : a≤b) {s t : Icc a b} (hst : s≤t) (i : ι) :
    (vectorPathLaw hab ι).map (fun w => w t i-w s i)=
      gaussianReal 0 (NNReal.mk (t.val-s.val) (sub_nonneg.mpr hst)) := by
  classical
  let times : Fin 2 → Icc a b := ![s,t]
  have ht : Monotone (fun k => (times k).val) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [times]
  have hG := (incrementValues_hasGaussianLaw (ι := ι) hab 1 times).eval ((0 : Fin 1),i)
  have hb := hG.map_eq_gaussianReal
  rw [incrementValues_mean hab 1 times,← covariance_self hG.aemeasurable,
    incrementValues_covariance hab 1 times ht,ite_eq_left rfl] at hb
  simpa [noisePathLaw_one,incrementValues,times,Real.toNNReal_of_nonneg (sub_nonneg.mpr hst)] using hb

/-- The actual scalar increment law, including repeated times and degenerate Gaussian variance. -/
theorem brownianCoordinateIncrement_law (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    (μ.prod (vectorPathLaw hab ι)).map (brownianCoordinateIncrement s t i)=
      gaussianReal 0 (NNReal.mk (t.val-s.val) (sub_nonneg.mpr hst)) := by
  have hm : Measurable (fun w : VectorPath a b ι => w t i-w s i) :=
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)).sub
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval s))
  change (μ.prod (vectorPathLaw hab ι)).map ((fun w : VectorPath a b ι => w t i-w s i) ∘ Prod.snd)=_
  rw [← Measure.map_map hm measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  exact coordinateIncrement_path_law hab hst i

theorem hasGaussianLaw_brownianCoordinateIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    HasGaussianLaw (brownianCoordinateIncrement s t i) (μ.prod (vectorPathLaw hab ι)) := by
  refine ⟨(measurable_brownianCoordinateIncrement s t i).aemeasurable,?_⟩
  rw [brownianCoordinateIncrement_law hab μ hst i]
  infer_instance

theorem integral_brownianCoordinateIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    (∫ ω,brownianCoordinateIncrement s t i ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  change (∫ ω,(id : ℝ → ℝ) (brownianCoordinateIncrement s t i ω) ∂μ.prod (vectorPathLaw hab ι))=0
  rw [← integral_map (measurable_brownianCoordinateIncrement s t i).aemeasurable measurable_id.aestronglyMeasurable,
    brownianCoordinateIncrement_law hab μ hst i]
  simp only [id_eq,integral_id_gaussianReal]

theorem memLp_brownianCoordinateIncrement_two (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    MemLp (brownianCoordinateIncrement s t i) 2 (μ.prod (vectorPathLaw hab ι)) :=
  (hasGaussianLaw_brownianCoordinateIncrement hab μ hst i).memLp_two

/-- Genuine L2 precedes integrability and the independent centered cross-term calculation. -/
theorem brownianHistory_crossTerm (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) (C : H × VectorPath a b ι → ℝ)
    (hC : Measurable[brownianHistoryFiltration hab s] C)
    (hC2 : MemLp C 2 (μ.prod (vectorPathLaw hab ι))) :
    Integrable (fun ω => C ω*brownianCoordinateIncrement s t i ω) (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,C ω*brownianCoordinateIncrement s t i ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  have hI := indepFun_history_coordinateIncrement hab μ hst i C hC
  have hG2 := (hasGaussianLaw_brownianCoordinateIncrement hab μ hst i).memLp_two
  refine ⟨hI.integrable_mul (hC2.integrable (by norm_num)) (hG2.integrable (by norm_num)),?_⟩
  have he := hI.integral_mul_eq_mul_integral hC2.aestronglyMeasurable hG2.aestronglyMeasurable
  change (∫ ω,C ω*brownianCoordinateIncrement s t i ω ∂μ.prod (vectorPathLaw hab ι))=
    (∫ ω,C ω ∂μ.prod (vectorPathLaw hab ι))*(∫ ω,brownianCoordinateIncrement s t i ω ∂μ.prod (vectorPathLaw hab ι)) at he
  rw [integral_brownianCoordinateIncrement hab μ hst i,mul_zero] at he
  exact he

end SqrtDiffusion.Diffusion
