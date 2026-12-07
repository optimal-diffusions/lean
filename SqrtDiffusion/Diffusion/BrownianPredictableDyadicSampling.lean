import SqrtDiffusion.Diffusion.BrownianProgressiveAverage
import SqrtDiffusion.Diffusion.BrownianTimeApproximation
import SqrtDiffusion.Diffusion.BrownianFiniteRefinement

/-! # Literal left-node arrays of backward averages

The finite arrays retain original absolute times, every history and the original
raw filtration. Fixed-average sampling convergence is proved; the diagonal
choice and arbitrary-progressive approximation are a separate next module.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian ProgressiveAverage Filter
open scoped Topology

/-- Affine image of the existing unit-interval dyadic grid. -/
def brownianApproximationTimes {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (j : Fin (2 ^ m + 1)) : Icc a b :=
  ⟨a + (b - a) * (gridTime m j).val, by
    have hj := (gridTime m j).property
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hj.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hj.2)]⟩

theorem monotone_brownianApproximationTimes {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (brownianApproximationTimes hab m) := by
  intro i j hij
  change a + (b-a) * ((i.val : ℝ) / (2:ℝ)^m) ≤
    a + (b-a) * ((j.val : ℝ) / (2:ℝ)^m)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

@[simp] theorem brownianApproximationTimes_first {a b : ℝ}
    (hab : a ≤ b) (m : ℕ) : (brownianApproximationTimes hab m 0).val = a := by
  simp [brownianApproximationTimes, gridTime, gridPoint]

@[simp] theorem brownianApproximationTimes_last {a b : ℝ}
    (hab : a ≤ b) (m : ℕ) :
    (brownianApproximationTimes hab m (Fin.last (2 ^ m))).val = b := by
  simp [brownianApproximationTimes, gridTime, gridPoint, Nat.cast_pow]

/-- The floor index is a cell index whenever the normalized time is below one. -/
theorem brownianApproximationIndex_lt (m : ℕ) (x : Icc (0:ℝ) 1)
    (hx : x.val < 1) : (dyadicIndex m x).val < 2 ^ m := by
  change ⌊(2:ℝ)^m * x.val⌋₊ < 2 ^ m
  rw [Nat.floor_lt (mul_nonneg (by positivity) x.property.1)]
  push_cast
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) m]

/-- Exact active cell, including a strict right inequality at a dyadic knot. -/
theorem brownianApproximationTimes_cell {a b : ℝ} (hab : a < b)
    (m : ℕ) (x : Icc (0:ℝ) 1) (hx : x.val < 1) :
    ∃ j : Fin (2 ^ m), j.castSucc = dyadicIndex m x ∧
      (brownianApproximationTimes hab.le m j.castSucc).val ≤ a + (b-a)*x.val ∧
      a + (b-a)*x.val < (brownianApproximationTimes hab.le m j.succ).val := by
  let j : Fin (2 ^ m) := ⟨(dyadicIndex m x).val, brownianApproximationIndex_lt m x hx⟩
  have hj : j.castSucc = dyadicIndex m x := Fin.ext rfl
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hj]
    change a + (b-a)*(dyadicTime m x).val ≤ a + (b-a)*x.val
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dyadicTime_le m x)
      (sub_nonneg.mpr hab.le))
  · have hu : x.val < (((dyadicIndex m x).val : ℝ)+1)/(2:ℝ)^m := by
      apply (lt_div_iff₀ (by positivity)).2
      simpa [dyadicIndex, mul_comm] using Nat.lt_floor_add_one ((2:ℝ)^m*x.val)
    simp only [brownianApproximationTimes, gridTime, gridPoint, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hu (sub_pos.mpr hab))

/-- Left nodes converge in original absolute time. -/
theorem tendsto_brownianApproximationLeft {a b : ℝ} (hab : a ≤ b)
    (x : Icc (0:ℝ) 1) :
    Filter.Tendsto (fun m =>
      (brownianApproximationTimes hab m (dyadicIndex m x)).val)
      Filter.atTop (𝓝 (a+(b-a)*x.val)) := by
  change Filter.Tendsto (fun m => a+(b-a)*(dyadicTime m x).val)
    Filter.atTop (𝓝 (a+(b-a)*x.val))
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_dyadicTime_val x))

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Actual average evaluated at the actual original left node. -/
def brownianAverageCoefficients (hab : a ≤ b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (j : Fin (2 ^ m)) : H × VectorPath a b ι → EuclideanSpace ℝ ι :=
  brownianProgressiveAverage (window a b n) theta
    (brownianApproximationTimes hab m j.castSucc)

theorem measurable_brownianAverageCoefficients (hab : a < b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta)
    (j : Fin (2 ^ m)) :
    Measurable[brownianHistoryFiltration hab.le
      (brownianApproximationTimes hab.le m j.castSucc)]
      (brownianAverageCoefficients hab.le n m theta j) :=
  measurable_brownianProgressiveAverage_at hab.le (window_pos hab n) theta htheta _

omit [MeasurableSpace H] in
theorem norm_brownianAverageCoefficients_le (hab : a < b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (j : Fin (2 ^ m)) (omega : H × VectorPath a b ι) :
    ‖brownianAverageCoefficients hab.le n m theta j omega‖ ≤ K :=
  norm_brownianProgressiveAverage_le (window_pos hab n) theta hK hbound _ omega

omit [MeasurableSpace H] in
/-- On a genuine half-open cell, the field is exactly the selected average. -/
theorem brownianAverageField_eq_left (hab : a < b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (x : Icc (0:ℝ) 1) (hx : x.val < 1) (omega : H × VectorPath a b ι) :
    brownianPredictableField (brownianApproximationTimes hab.le m)
      (brownianAverageCoefficients hab.le n m theta) (a+(b-a)*x.val) omega =
    brownianProgressiveAverage (window a b n) theta
      (brownianApproximationTimes hab.le m (dyadicIndex m x)) omega := by
  obtain ⟨j, hj, hleft, hright⟩ := brownianApproximationTimes_cell hab m x hx
  rw [brownianPredictableField_eq_cell _ (monotone_brownianApproximationTimes hab.le m)
    _ j _ ⟨hleft, hright⟩]
  simp only [brownianAverageCoefficients, hj]

/-- Fixed-average sampling converges on every raw history at every time below b. -/
theorem tendsto_brownianAverageField (hab : a < b) (n : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (t : ℝ) (ht : t ∈ Ico a b) (omega : H × VectorPath a b ι) :
    Tendsto (fun m => brownianPredictableField (brownianApproximationTimes hab.le m)
      (brownianAverageCoefficients hab.le n m theta) t omega) atTop
      (𝓝 (brownianProgressiveAverage (window a b n) theta t omega)) := by
  let x : Icc (0:ℝ) 1 := ⟨(t-a)/(b-a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
    · exact (div_le_one (sub_pos.mpr hab)).2 (by linarith [ht.2])⟩
  have hx : x.val < 1 := (div_lt_one (sub_pos.mpr hab)).2 (by linarith [ht.2])
  have he : a+(b-a)*x.val = t := by
    dsimp [x]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  have hl := (continuous_brownianProgressiveAverage hab.le theta htheta hK hbound
    (window a b n) omega).continuousAt.tendsto.comp
    (tendsto_brownianApproximationLeft hab.le x)
  simp only [Function.comp_def] at hl
  have hident (m : ℕ) := brownianAverageField_eq_left hab n m theta x hx omega
  rw [he] at hl
  simpa only [he] using hl.congr' (Eventually.of_forall fun m => (hident m).symm)

/-- Actual squared sampling error on the original time-first carrier. -/
def brownianAverageSamplingError (hab : a ≤ b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (p : ℝ × (H × VectorPath a b ι)) : ℝ :=
  ‖brownianPredictableField (brownianApproximationTimes hab m)
      (brownianAverageCoefficients hab n m theta) p.1 p.2 -
    brownianProgressiveAverage (window a b n) theta p.1 p.2‖^2

theorem measurable_brownianAverageSamplingError (hab : a < b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta) :
    Measurable (brownianAverageSamplingError hab.le n m theta) :=
  ((measurable_brownianPredictableField hab.le _ _
    (measurable_brownianAverageCoefficients hab n m theta htheta)).sub
    (measurable_brownianProgressiveAverage hab.le (window_pos hab n) theta htheta)).norm.pow_const 2

omit [MeasurableSpace H] in
theorem brownianAverageSamplingError_bound (hab : a < b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (p : ℝ × (H × VectorPath a b ι)) :
    ‖brownianAverageSamplingError hab.le n m theta p‖ ≤ 4*K^2 := by
  have ha := norm_brownianPredictableField_le _
    (monotone_brownianApproximationTimes hab.le m) _ K hK
    (norm_brownianAverageCoefficients_le hab n m theta hK hbound) p.1 p.2
  have hb := norm_brownianProgressiveAverage_le (window_pos hab n) theta hK hbound p.1 p.2
  have hdiff := (norm_sub_le _ _).trans (add_le_add ha hb)
  rw [brownianAverageSamplingError, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (K+K)^2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    _ = 4*K^2 := by ring

theorem integrable_brownianAverageSamplingError (hab : a < b)
    (mu : Measure H) [IsProbabilityMeasure mu] (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) :
    Integrable (brownianAverageSamplingError hab.le n m theta)
      ((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))) := by
  exact (integrable_const (4*K^2)).mono'
    (measurable_brownianAverageSamplingError hab n m theta htheta).aestronglyMeasurable
    (Eventually.of_forall (brownianAverageSamplingError_bound hab n m theta hK hbound))

/-- Fixed-average error tends to zero by actual finite-measure dominated convergence. -/
theorem tendsto_integral_brownianAverageSamplingError (hab : a < b)
    (mu : Measure H) [IsProbabilityMeasure mu] (n : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) :
    Tendsto (fun m => ∫ p, brownianAverageSamplingError hab.le n m theta p
      ∂((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))))
      atTop (𝓝 (0:ℝ)) := by
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), t ∈ Ico a b := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hp : ∀ᵐ p : ℝ × (H × VectorPath a b ι)
      ∂((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))),
      p.1 ∈ Ico a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst)).2
    filter_upwards [ht] with t ht
    exact Eventually.of_forall fun _ => ht
  have hl : ∀ᵐ p : ℝ × (H × VectorPath a b ι)
      ∂((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))),
      Tendsto (fun m => brownianAverageSamplingError hab.le n m theta p)
        atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hp] with p hp
    have h := tendsto_brownianAverageField hab n theta htheta hK hbound p.1 hp p.2
    simpa [brownianAverageSamplingError] using
      ((h.sub_const (brownianProgressiveAverage (window a b n) theta p.1 p.2)).norm.pow 2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := (volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι)))
    (fun _ => 4*K^2)
    (fun m => (measurable_brownianAverageSamplingError hab n m theta htheta).aestronglyMeasurable)
    (integrable_const _)
    (fun m => Eventually.of_forall (brownianAverageSamplingError_bound hab n m theta hK hbound)) hl

end SqrtDiffusion.Diffusion
