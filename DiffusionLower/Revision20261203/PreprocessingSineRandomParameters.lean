import DiffusionLower.Revision20261203.PreprocessingSineSignGeometry
import DiffusionLower.Revision20261203.PreprocessingSineOrthantAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The hidden discrete parameters in the small-smoothing experiment:
each attempted query can meet at most one of the k geometric
frequency windows, and the sign of a still-unseen book is unbiased. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

def sineFrequencyIndexLaw (k : ℕ) : Measure (Fin k) :=
  ((k:ℝ≥0∞)⁻¹) • Measure.count

theorem sineFrequencyIndexLaw_probability {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (sineFrequencyIndexLaw k) := by
  constructor
  unfold sineFrequencyIndexLaw
  rw [Measure.smul_apply,smul_eq_mul]
  have hC : (Measure.count : Measure (Fin k)) univ=(k:ℝ≥0∞) := by
    simp
  rw [hC,ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top _)]

theorem sineFrequencyIndexLaw_singleton {k : ℕ} (i : Fin k) :
    sineFrequencyIndexLaw k ({i}:Set (Fin k))=(k:ℝ≥0∞)⁻¹ := by
  simp [sineFrequencyIndexLaw,Measure.smul_apply,smul_eq_mul]

theorem sine_frequency_window_probability {k : ℕ} {B M lo hi s : ℝ}
    (hB : 1 < B) (hM : 0 < M) (hlo : 0 < lo) (hSep : hi < B*lo) :
    sineFrequencyIndexLaw k {i | lo ≤ s*(M*B^(i:ℕ)) ∧ s*(M*B^(i:ℕ)) ≤ hi} ≤ (k:ℝ≥0∞)⁻¹ := by
  let F := {i : Fin k | lo ≤ s*(M*B^(i:ℕ)) ∧ s*(M*B^(i:ℕ)) ≤ hi}
  by_cases h : F.Nonempty
  · obtain ⟨j,hj⟩ := h
    have hSub : F ⊆ {j} := by
      intro i hi
      apply Fin.ext
      exact geometric_frequency_window_unique hB hM hlo hSep hi.1 hi.2 hj.1 hj.2
    exact (measure_mono hSub).trans_eq (sineFrequencyIndexLaw_singleton j)
  · have hF : F=∅ := Set.not_nonempty_iff_eq_empty.1 h
    change sineFrequencyIndexLaw k F≤_
    rw [hF,measure_empty]
    exact zero_le

def sineRandomSign : Measure Bool := ((1/2:ℝ≥0∞)) • Measure.count

theorem isProbabilityMeasure_sineRandomSign : IsProbabilityMeasure sineRandomSign := by
  constructor
  unfold sineRandomSign
  rw [Measure.smul_apply,smul_eq_mul,Measure.count_univ]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem sineRandomSign_mean_zero : (∫ b, orthantSign b ∂sineRandomSign)=0 := by
  unfold sineRandomSign
  rw [integral_smul_measure,integral_count,Fintype.sum_bool]
  simp [orthantSign]

theorem sine_hidden_reference_signed_mean_zero {k : ℕ}
    (freq : Fin k → ℝ) (x : ℝ) :
    (∫ p : Bool × Fin k, orthantSign p.1*sin (freq p.2*x)
      ∂sineRandomSign.prod (sineFrequencyIndexLaw k))=0 := by
  rw [integral_prod_mul (fun b => orthantSign b) (fun i => sin (freq i*x)),
    sineRandomSign_mean_zero,zero_mul]

end
end DiffusionLower.Revision20261203
