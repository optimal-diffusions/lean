import DiffusionLower.Revision20261203.PreprocessingLabeledLowGate

/-! The actual one-label bad gate event and its sharp probability under a
physical noisy label. Also integrates the conditional public-label score
coefficient without charging a hard misclassification on every point. -/

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}

omit [Nonempty I] in
theorem measurableSet_isolatedLabel (c : I → Euc r) (j : I) :
    MeasurableSet {z | isolatedLabel c z j} := by
  let E := fun i => {z : Euc r | ⟪z-c j,c i-c j⟫ < ‖c i-c j‖^2/4}
  have hn (i : I) : MeasurableSet (E i) := measurableSet_lt (by fun_prop) measurable_const
  have hE : {z | isolatedLabel c z j}=⋂ i : I, ⋂ _ : i≠j, E i := by
    ext z
    simp only [isolatedLabel,mem_ofPred_eq,mem_iInter,E]
  rw [hE]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hn i))

omit [Nonempty I] in
theorem true_smoothed_label_failure (c : I → Euc r) (j : I) {a t : ℝ}
    (ha : 0<a) (ht : 0<t) (hC : ∀ i ≠ j, a≤‖c i-c j‖^2) :
    smoothed (Measure.dirac (c j)) t {z | ¬isolatedLabel c z j} ≤
      ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t))) := by
  let G := stdGaussian (Euc r)
  have H := stdGaussian_isolation_failure_bound c j ha ht hC
  have hS : MeasurableSet {z | ¬isolatedLabel c z j} :=
    (measurableSet_isolatedLabel c j).compl
  rw [smoothed_dirac,Measure.map_apply (by fun_prop) hS]
  change G {z | ¬ isolatedLabel c (c j+Real.sqrt t • z) j} ≤ _
  have H' := ENNReal.ofReal_le_ofReal H
  change ENNReal.ofReal (Measure.real G _)≤_ at H'
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at H'
  exact H'

omit [Nonempty I] in
theorem true_smoothed_label_bad_gate (c : I → Euc r) (j : I) {a t T : ℝ}
    (ha : 0<a) (ht : 0<t) (hT : 0<T)
    (hC : ∀ i ≠ j, a≤‖c i-c j‖^2)
    (hsmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T)) ≤ 1/4) :
    smoothed (Measure.dirac (c j)) t {z | ¬3/4≤denseLabelWeight c T z j} ≤
      ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t))) := by
  apply (measure_mono ?_).trans (true_smoothed_label_failure c j ha ht hC)
  intro z hz hi
  have H := isolatedLabel_dense_weight c z hT hC hi
  exact hz (by linarith only [H,hsmall])

theorem true_smoothed_label_center_error_weight (c : I → Euc r) (j : I) {a t : ℝ}
    (ha : 0<a) (ht : 0<t) (hC : ∀ i ≠ j, a≤‖c i-c j‖^2) :
    (∫⁻ z, ENNReal.ofReal ((1-denseLabelWeight c t z j)^2)
      ∂smoothed (Measure.dirac (c j)) t) ≤
      ENNReal.ofReal (((Fintype.card I:ℝ)*Real.exp (-a/(4*t)))^2)+
        ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t))) := by
  let P := smoothed (Measure.dirac (c j)) t
  let _ := isProbabilityMeasure_smoothed (Measure.dirac (c j)) t
  let E := {z | ¬isolatedLabel c z j}
  let q := (Fintype.card I:ℝ)*Real.exp (-a/(4*t))
  have hE : MeasurableSet E := (measurableSet_isolatedLabel c j).compl
  have hQ : 0≤q := by unfold q; positivity
  have h (z : Euc r) : 0≤1-denseLabelWeight c t z j := by
    apply sub_nonneg.2
    rw [← sum_denseLabelWeight c t z]
    exact Finset.single_le_sum (fun i _ => denseLabelWeight_nonneg c t z i) (Finset.mem_univ _)
  calc
    _ ≤ ∫⁻ z, (1:ℝ≥0∞)*E.indicator (fun _ => 1) z+ENNReal.ofReal (q^2) ∂P := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ((1-denseLabelWeight c t z j)^2)≤
        (1:ℝ≥0∞)*E.indicator (fun _ => 1) z+ENNReal.ofReal (q^2)
      by_cases hz : isolatedLabel c z j
      · rw [indicator_of_notMem (show z∉E from by exact not_not.2 hz),mul_zero,zero_add]
        exact ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (h z) hQ).2 (isolatedLabel_dense_weight c z ht hC hz))
      · rw [indicator_of_mem (show z∈E from hz),mul_one]
        have H : (1-denseLabelWeight c t z j)^2≤1 := by
          have hw := denseLabelWeight_nonneg c t z j
          have hT : 1-denseLabelWeight c t z j ≤ 1 := by linarith only [hw]
          simpa only [one_pow] using (sq_le_sq₀ (h z) zero_le_one).2 hT
        exact ((ENNReal.ofReal_le_ofReal H).trans_eq ENNReal.ofReal_one).trans le_self_add
    _ = P E+ENNReal.ofReal (q^2) := by
      simp only [one_mul]
      rw [lintegral_add_left (measurable_const.indicator hE),lintegral_indicator_const hE,
        lintegral_const,measure_univ,mul_one,one_mul]
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add le_rfl (true_smoothed_label_failure c j ha ht hC)

end
end DiffusionLower.Revision20261203
