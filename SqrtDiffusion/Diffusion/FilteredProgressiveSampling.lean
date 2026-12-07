import SqrtDiffusion.Diffusion.FilteredBrownianFiniteRefinement
import SqrtDiffusion.Diffusion.BrownianPredictableDyadicSampling

/-! Actual deterministic left sampling of generic backward averages. The
filtration and finite probability measure are arbitrary; no Brownian law is
used in this approximation construction. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian ProgressiveAverage
open scoped Topology
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ}
variable (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))

def filteredAverageCoefficients (hab : a ≤ b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (j : Fin (2^m)) : Ω → EuclideanSpace ℝ ι :=
  backward (window a b n) (intervalZero theta) (brownianApproximationTimes hab m j.castSucc)

theorem measurable_filteredAverageCoefficients (hab : a < b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (htheta : IsProgressive F theta)
    (j : Fin (2^m)) : Measurable[F (brownianApproximationTimes hab.le m j.castSucc)]
      (filteredAverageCoefficients hab.le n m theta j) :=
  measurable_backward_at F (window_pos hab n) theta htheta _

omit [MeasurableSpace Ω] in
theorem norm_filteredAverageCoefficients_le (hab : a < b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hK : 0 ≤ K)
    (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) (j : Fin (2^m)) (omega : Ω) :
    ‖filteredAverageCoefficients hab.le n m theta j omega‖ ≤ K :=
  backward_norm_le (window_pos hab n) (intervalZero theta)
    (intervalZero_norm_le theta hK hbound) _ omega

omit [MeasurableSpace Ω] in
theorem filteredAverageField_eq_left (hab : a < b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (x : Icc (0:ℝ) 1) (hx : x.val < 1) (omega : Ω) :
    filteredPredictableField (brownianApproximationTimes hab.le m)
      (filteredAverageCoefficients hab.le n m theta) (a+(b-a)*x.val) omega =
      backward (window a b n) (intervalZero theta)
        (brownianApproximationTimes hab.le m (dyadicIndex m x)) omega := by
  exact brownianAverageField_eq_left hab n m
    (fun t (p : Ω × VectorPath a b ι) => theta t p.1) x hx (omega,0)

theorem tendsto_filteredAverageField (hab : a < b) (n : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (htheta : IsProgressive F theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (t : ℝ) (ht : t ∈ Ico a b) (omega : Ω) :
    Tendsto (fun m => filteredPredictableField (brownianApproximationTimes hab.le m)
      (filteredAverageCoefficients hab.le n m theta) t omega) atTop
      (𝓝 (backward (window a b n) (intervalZero theta) t omega)) := by
  let x : Icc (0:ℝ) 1 := ⟨(t-a)/(b-a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
    · exact (div_le_one (sub_pos.mpr hab)).2 (by linarith [ht.2])⟩
  have hx : x.val < 1 := (div_lt_one (sub_pos.mpr hab)).2 (by linarith [ht.2])
  have he : a+(b-a)*x.val=t := by
    dsimp [x]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  have hi := integrable_intervalZero theta (measurable_process F hab.le theta htheta) hK hbound omega
  have hl := (continuous_backward (window a b n) (intervalZero theta) omega hi).continuousAt.tendsto.comp
    (tendsto_brownianApproximationLeft hab.le x)
  simp only [Function.comp_def] at hl
  have hident (m : ℕ) := filteredAverageField_eq_left hab n m theta x hx omega
  rw [he] at hl
  simpa only [he] using hl.congr' (Eventually.of_forall fun m => (hident m).symm)

def filteredAverageSamplingError (hab : a ≤ b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (p : ℝ × Ω) : ℝ :=
  ‖filteredPredictableField (brownianApproximationTimes hab m)
      (filteredAverageCoefficients hab n m theta) p.1 p.2-
    backward (window a b n) (intervalZero theta) p.1 p.2‖^2

theorem measurable_filteredAverageSamplingError (hab : a < b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (htheta : IsProgressive F theta) :
    Measurable (filteredAverageSamplingError hab.le n m theta) :=
  ((measurable_filteredPredictableField _ _
    (measurable_filteredAverageCoefficients F hab n m theta htheta)).sub
    (measurable_backward (window_pos hab n) (intervalZero theta)
      (measurable_intervalZero theta (measurable_process F hab.le theta htheta)))).norm.pow_const 2

omit [MeasurableSpace Ω] in
theorem filteredAverageSamplingError_bound (hab : a < b) (n m : ℕ)
    (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hK : 0 ≤ K)
    (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) (p : ℝ × Ω) :
    ‖filteredAverageSamplingError hab.le n m theta p‖ ≤ 4*K^2 := by
  have ha := norm_filteredPredictableField_le _ (monotone_brownianApproximationTimes hab.le m) _ K hK
    (norm_filteredAverageCoefficients_le hab n m theta hK hbound) p.1 p.2
  have hb := backward_norm_le (window_pos hab n) (intervalZero theta)
    (intervalZero_norm_le theta hK hbound) p.1 p.2
  have hd := (norm_sub_le _ _).trans (add_le_add ha hb)
  rw [filteredAverageSamplingError,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (K+K)^2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    _ = _ := by ring

theorem integrable_filteredAverageSamplingError (hab : a < b) (Q : Measure Ω) [IsFiniteMeasure Q]
    (n m : ℕ) (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (htheta : IsProgressive F theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) :
    Integrable (filteredAverageSamplingError hab.le n m theta) ((volume.restrict (Icc a b)).prod Q) :=
  (integrable_const (4*K^2)).mono'
    (measurable_filteredAverageSamplingError F hab n m theta htheta).aestronglyMeasurable
    (Eventually.of_forall (filteredAverageSamplingError_bound hab n m theta hK hbound))

/-- Fixed-average sampling convergence is derived by genuine finite-measure
DCT, on the actual original probability carrier. -/
theorem tendsto_integral_filteredAverageSamplingError (hab : a < b) (Q : Measure Ω) [IsFiniteMeasure Q]
    (n : ℕ) (theta : Icc a b → Ω → EuclideanSpace ℝ ι) (htheta : IsProgressive F theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) :
    Tendsto (fun m => ∫ p,filteredAverageSamplingError hab.le n m theta p
      ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0:ℝ)) := by
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b),t ∈ Ico a b := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hp : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Icc a b)).prod Q),p.1 ∈ Ico a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst)).2
    filter_upwards [ht] with t ht
    exact Eventually.of_forall fun _ => ht
  have hl : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Icc a b)).prod Q),
      Tendsto (fun m => filteredAverageSamplingError hab.le n m theta p) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hp] with p hp
    have hh := tendsto_filteredAverageField F hab n theta htheta hK hbound p.1 hp p.2
    simpa [filteredAverageSamplingError] using
      ((hh.sub_const (backward (window a b n) (intervalZero theta) p.1 p.2)).norm.pow 2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := (volume.restrict (Icc a b)).prod Q) (fun _ => 4*K^2)
    (fun m => (measurable_filteredAverageSamplingError F hab n m theta htheta).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall
      (filteredAverageSamplingError_bound hab n m theta hK hbound)) hl

end SqrtDiffusion.Diffusion
