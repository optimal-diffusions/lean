import DiffusionLower.Revision20261203.PreprocessingWrappedVisibilityCut
import DiffusionLower.Revision20261203.PreprocessingWrappedBlindScale

/-! Exact conditional mixture of the private integer size, threshold,
and retained words. Different sizes keep their native tensor dimension. -/
open MeasureTheory ProbabilityTheory Set Real
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000

variable {m k : ℕ}

abbrev WrappedPrivateBook (m : ℕ) (n : Fin k → ℕ) :=
  Σ i : Fin k, ℝ × (Fin (n i) → Fin m → ℝ)

theorem wrapped_measurable_sigma_section {J : Type*} {X : J → Type*}
    [∀ i, MeasurableSpace (X i)] (i : J) : Measurable (Sigma.mk (β:=X) i) := by
  intro E hE
  change @MeasurableSet _ (MeasurableSpace.map (Sigma.mk (β:=X) i) inferInstance) E
  exact (MeasurableSpace.measurableSet_iInf.1 hE) i

theorem wrapped_measurable_from_sigma_sections {J Y : Type*} {X : J → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (f : (Σ i, X i) → Y)
    (h : ∀ i, Measurable (f ∘ Sigma.mk (β:=X) i)) : Measurable f := by
  intro E hE
  change @MeasurableSet _ (⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance) (f ⁻¹' E)
  apply MeasurableSpace.measurableSet_iInf.2
  intro i
  exact h i hE

def wrappedPrivateBookLaw (n : Fin k → ℕ) (ell v T θ lo hi : ℝ) :
    Measure (WrappedPrivateBook m n) :=
  ∑ i : Fin k, ((k:ℝ≥0∞)⁻¹) •
    (((wrappedUniformThresholdLaw lo hi).prod
      (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i))
        (originalWrappedRetentionEvent ell v T θ m (n i)))).map (Sigma.mk i))

theorem wrapped_privateBook_probability (n : Fin k → ℕ) (hk : 0<k)
    {ell v T θ lo hi : ℝ} (hl : 0<ell) (hInt : lo<hi)
    (hH : ∀ i, (1/2:ℝ≥0∞) ≤ (iidLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i)) (originalWrappedRetentionEvent ell v T θ m (n i))) :
    IsProbabilityMeasure (wrappedPrivateBookLaw n ell v T θ lo hi : Measure (WrappedPrivateBook m n)) := by
  constructor
  let μ := wrappedUniformThresholdLaw lo hi
  let _ : IsProbabilityMeasure μ := wrappedUniformThresholdLaw_probability hInt
  let ν := fun i => retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i))
    (originalWrappedRetentionEvent ell v T θ m (n i))
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ (i : Fin k) : IsProbabilityMeasure (ν i) := retainedBookLaw_probability _ _
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) (hH i))) (measure_ne_top _ _)
  have H (i : Fin k) : ((μ.prod (ν i)).map (Sigma.mk (β:=fun j : Fin k => ℝ × (Fin (n j) → Fin m → ℝ)) i)) univ=1 := by
    rw [Measure.map_apply (wrapped_measurable_sigma_section i) MeasurableSet.univ,preimage_univ,measure_univ]
  unfold wrappedPrivateBookLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  calc
    _ = ∑ _i : Fin k, (k:ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [H i,mul_one]
    _ = 1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.ne_of_gt hk)) (ENNReal.natCast_ne_top k)

theorem wrappedPrivateCloud_measurable (n : Fin k → ℕ) (ell v : ℝ) :
    Measurable (fun p : WrappedPrivateBook m n =>
      periodicPayload (wrappedPhaseCloud p.2.2) ell v) := by
  apply wrapped_measurable_from_sigma_sections
  intro i
  have hCloud : Measurable (wrappedPhaseCloud (n:=n i) (m:=m)) := by
    exact Measurable.of_eval (fun j => (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply j))
  exact (wrapped_periodicPayload_measurable ell v).comp (hCloud.comp measurable_snd)

theorem wrappedPrivateThreshold_measurable (n : Fin k → ℕ) :
    Measurable (fun p : WrappedPrivateBook m n => p.2.1) := by
  apply wrapped_measurable_from_sigma_sections
  intro i
  exact measurable_fst

end
end DiffusionLower.Revision20261203
