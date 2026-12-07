import SqrtDiffusion.Posterior.TiltConditioningTails
import SqrtDiffusion.Posterior.GaussianTiltMean

/-! # Actual mean recentering after probability restriction -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The centered restricted signal subtracts the actual conditional Bochner mean. -/
def tiltConditioningCenteredSignal (μ : Measure Ω) (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  U ω - tiltConditioningMean μ r U R

omit [IsProbabilityMeasure μ] in
theorem measurable_tiltConditioningCenteredSignal (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    Measurable (tiltConditioningCenteredSignal μ r U R) := hU.sub measurable_const

theorem integral_tiltConditioningCenteredSignal (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    (∫ ω, tiltConditioningCenteredSignal μ r U R ω ∂tiltConditioningLaw μ r U R) = 0 := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hi := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable (by norm_num)
  unfold tiltConditioningCenteredSignal
  rw [integral_sub hi (integrable_const _)]
  simp [tiltConditioningMean]

omit [IsProbabilityMeasure μ] in
theorem ae_tiltConditioningCenteredSignal_bounds (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    ∀ᵐ ω ∂tiltConditioningLaw μ r U R,
      ‖tiltConditioningCenteredSignal μ r U R ω‖ ≤ R + ‖tiltConditioningMean μ r U R‖ ∧
      |⟪r, tiltConditioningCenteredSignal μ r U R ω⟫| ≤ R ^ 2 + |⟪r, tiltConditioningMean μ r U R⟫| := by
  filter_upwards [ae_tiltConditioningLaw_bounds r U hU R] with ω hω
  constructor
  · exact (norm_sub_le _ _).trans (add_le_add hω.1 le_rfl)
  · unfold tiltConditioningCenteredSignal
    rw [inner_sub_right]
    exact (abs_sub _ _).trans (add_le_add hω.2 le_rfl)

omit [IsProbabilityMeasure μ] in
theorem memLp_tiltConditioningCenteredSignal (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (p : ℝ≥0∞) :
    MemLp (tiltConditioningCenteredSignal μ r U R) p (tiltConditioningLaw μ r U R) := by
  have : IsFiniteMeasure (tiltConditioningLaw μ r U R) := by unfold tiltConditioningLaw; infer_instance
  exact (memLp_tiltConditioningLaw (μ := μ) r U hU R p).sub (memLp_const _)

omit [IsProbabilityMeasure μ] in
theorem tiltConditioningMean_eq_realCoordinateMean (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    tiltConditioningMean μ r U R = realCoordinateMean (tiltConditioningLaw μ r U R) U := by
  have : IsFiniteMeasure (tiltConditioningLaw μ r U R) := by unfold tiltConditioningLaw; infer_instance
  have hi := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable (by norm_num)
  ext i
  simpa only [tiltConditioningMean, realCoordinateMean, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm

omit [IsProbabilityMeasure μ] in
/-- The centered restricted second moment is exactly its actual covariance. -/
theorem secondMoment_tiltConditioningCenteredSignal_eq (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    secondMomentMatrix (μ := tiltConditioningLaw μ r U R) (tiltConditioningCenteredSignal μ r U R) =
      realCenteredSecondMoment (tiltConditioningLaw μ r U R) U := by
  unfold tiltConditioningCenteredSignal realCenteredSecondMoment
  rw [tiltConditioningMean_eq_realCoordinateMean r U hU R]

/-- The covariance identity retains the actual restricted raw moment and mean rank-one term. -/
theorem covariance_tiltConditioningLaw_eq_sub_mean (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    realCenteredSecondMoment (tiltConditioningLaw μ r U R) U = fun i j =>
      secondMomentMatrix (μ := tiltConditioningLaw μ r U R) U i j -
        tiltConditioningMean μ r U R i * tiltConditioningMean μ r U R j := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hi2 := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable_norm_pow'
  have hi := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable (by norm_num)
  have hf (i : ι) : Integrable (fun ω => U ω i) (tiltConditioningLaw μ r U R) := by
    simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi
  have hs (i j : ι) : Integrable (fun ω => U ω i * U ω j) (tiltConditioningLaw μ r U R) := by
    have h := integrable_coordinate_product_of_weighted_norm_sq (fun _ => 1) U measurable_const hU
      (by simpa using hi2) i j
    simpa using h
  rw [realCenteredSecondMoment_eq_sub_rank_one U hf hs, ← tiltConditioningMean_eq_realCoordinateMean r U hU R]

theorem norm_tiltConditioningMean_le_radius (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) : ‖tiltConditioningMean μ r U R‖ ≤ R := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hi := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable (by norm_num)
  apply (norm_integral_le_integral_norm U).trans
  have h := integral_mono_ae hi.norm (integrable_const R)
    ((ae_tiltConditioningLaw_bounds (μ := μ) r U hU R).mono fun _ h => h.1)
  simpa using h

theorem abs_inner_tiltConditioningMean_le_radius_sq (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) : |⟪r, tiltConditioningMean μ r U R⟫| ≤ R ^ 2 := by
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hi := (memLp_tiltConditioningLaw (μ := μ) r U hU R 2).integrable (by norm_num)
  unfold tiltConditioningMean
  rw [← integral_inner hi r]
  have hip : Integrable (fun ω => ⟪r, U ω⟫) (tiltConditioningLaw μ r U R) := hi.const_inner r
  apply (show |∫ ω, ⟪r, U ω⟫ ∂tiltConditioningLaw μ r U R| ≤
    ∫ ω, |⟪r, U ω⟫| ∂tiltConditioningLaw μ r U R from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => ⟪r, U ω⟫)).trans
  have h := integral_mono_ae (by simpa only [Real.norm_eq_abs] using hip.norm) (integrable_const (R ^ 2))
    ((ae_tiltConditioningLaw_bounds (μ := μ) r U hU R).mono fun _ h => h.2)
  simpa using h

end SqrtDiffusion.Posterior
