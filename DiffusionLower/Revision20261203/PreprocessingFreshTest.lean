import DiffusionLower.Revision20261203.PreprocessingFreshRecognition
import SqrtDiffusion.Probability.TotalVariationDensity

/-! The signed-test version of the fresh discrepancy ledger. It proves
the small-smoothing bound's true-output error comparison without assuming
that a public reference has finite expectation or even always halts. -/

open MeasureTheory Set SqrtDiffusion SqrtDiffusion.Probability ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {X : Type*} [MeasurableSpace X]

theorem signed_test_expectation_gap_le_TV
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂P)-(∫ x, f x ∂Q)| ≤ 2*totalVariationDistance P Q := by
  let W := P+Q
  have hP : P ≪ W := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ W := Measure.AbsolutelyContinuous.rfl.add_right' P
  let p : X → ℝ := fun x => (P.rnDeriv W x).toReal
  let q : X → ℝ := fun x => (Q.rnDeriv W x).toReal
  have hp : Integrable p W := integrable_toReal_rnDeriv W P
  have hq : Integrable q W := integrable_toReal_rnDeriv W Q
  have hpF : Integrable (p*f) W := by
    apply hp.norm.mono' ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul hf).aestronglyMeasurable
    filter_upwards [] with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (f x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have hqF : Integrable (q*f) W := by
    apply hq.norm.mono' ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul hf).aestronglyMeasurable
    filter_upwards [] with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (f x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have hP₁ : (∫ x, f x ∂P)=(∫ x, (p*f) x ∂W) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hP,
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        ((Measure.rnDeriv_ne_top _ _).mono (fun _ h => h.lt_top))]
    rfl
  have hQ₁ : (∫ x, f x ∂Q)=(∫ x, (q*f) x ∂W) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hQ,
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        ((Measure.rnDeriv_ne_top _ _).mono (fun _ h => h.lt_top))]
    rfl
  rw [hP₁,hQ₁,← integral_sub hpF hqF,totalVariationDistance_eq_integral_abs P Q W hP hQ]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans ?_ (le_of_eq (by ring : (∫ x, |p x-q x| ∂W) = 2*((∫ x, |p x-q x| ∂W)/2)))
  apply integral_mono (hpF.sub hqF).abs (hp.sub hq).abs
  intro x
  change |p x*f x-q x*f x| ≤ |p x-q x|
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem bounded_signed_test_same_off_event
    (ν : Measure X) [IsProbabilityMeasure ν] (f g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf' : ∀ x, |f x| ≤ 1)
    (hg' : ∀ x, |g x| ≤ 1) {E : Set X} (hE : MeasurableSet E)
    (hAgree : ∀ x ∉ E, f x=g x) :
    |(∫ x, f x ∂ν)-(∫ x, g x ∂ν)| ≤ 2*ν.real E := by
  classical
  have hF : Integrable f ν := Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hf')
  have hG : Integrable g ν := Integrable.mono' (integrable_const (1:ℝ)) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hg')
  have hD := (hF.sub hG).norm
  have hLe (x : X) : ‖f x-g x‖ ≤ E.indicator (fun _ => (2:ℝ)) x := by
    rw [Real.norm_eq_abs]
    by_cases h : x∈E
    · rw [indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith [hf' x,hg' x])
    · rw [indicator_of_notMem h,hAgree x h,sub_self,abs_zero]
  rw [← integral_sub hF hG,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, E.indicator (fun _ => (2:ℝ)) x ∂ν :=
      integral_mono hD ((integrable_const _).indicator hE) hLe
    _ = _ := by rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]

variable {S C Ω Q R O : Type*} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

theorem fresh_signed_test_charged_to_actual_queries
    (A : Algorithm Ω Q R O) (seed : S → Ω) (ν : Measure S) (τ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (ref : S → Q → R) (hid : S → C → Q → R) (W : S → C → Set Q)
    (test : S → C → O → ℝ) (ht : ∀ s c o, |test s c o| ≤ 1)
    (hAgree : ∀ s c t, t ∉ W s c → hid s c t=ref s t)
    {ρ q : ℝ≥0∞} (hBoundFinite : 6*ρ*q ≠ ∞)
    (hMeas : ∀ s t, MeasurableSet {c | t ∈ W s c})
    (hVis : ∀ s t, τ {c | t ∈ W s c} ≤ ρ)
    (hJointCount : Measurable (fun p : S × C => A.queryCount (hid p.1 p.2) (seed p.1)))
    (hJointHit : MeasurableSet {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2})
    (href : Measurable (fun p : S × C => test p.1 p.2 (A.result (ref p.1) (seed p.1))))
    (htrue : Measurable (fun p : S × C => test p.1 p.2 (A.result (hid p.1 p.2) (seed p.1))))
    (hq : (∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) ≤ q) :
    |(∫ p : S × C, test p.1 p.2 (A.result (hid p.1 p.2) (seed p.1)) ∂(ν.prod τ)) -
      (∫ p : S × C, test p.1 p.2 (A.result (ref p.1) (seed p.1)) ∂(ν.prod τ))| ≤
      2*(6*ρ*q).toReal := by
  let E := {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
    A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2}
  have hE : (ν.prod τ) E ≤ 6*ρ*q :=
    fresh_disagreement_average_charges_actual_count A seed ν τ ref hid W hAgree
      hMeas hVis hJointCount hJointHit hq
  apply (bounded_signed_test_same_off_event (ν.prod τ) _ _ htrue href
    (fun p => ht _ _ _) (fun p => ht _ _ _) hJointHit ?_).trans
  · exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hBoundFinite).2 hE)
      (by norm_num)
  · intro p hp
    rw [public_reference_result_eq_when_no_hit A (seed p.1) (ref p.1) (hid p.1 p.2)
        (W p.1 p.2) (hAgree p.1 p.2) hp]

end
end DiffusionLower.Revision20261203
