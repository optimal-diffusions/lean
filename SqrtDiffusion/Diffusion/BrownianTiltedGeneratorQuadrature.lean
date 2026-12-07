import SqrtDiffusion.Diffusion.BrownianTiltedHessianCorrection
import SqrtDiffusion.Diffusion.DyadicOperatorIntegralL1
import SqrtDiffusion.Diffusion.DyadicRiemann
import SqrtDiffusion.Channel.CompactTestIntegrability

/-! # Literal bounded-drift and expected-Laplacian quadrature under the actual tilt -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage Filter
open scoped Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The original scaled path, with its raw initial value retained. -/
def brownianScaledExtendedValue (hab : a ≤ b) (sigma u : ℝ)
    (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  sigma • ω.2 (projIcc a b hab u)

/-- The literal bounded progressive drift; only the coefficient is zero-extended. -/
def brownianTiltedDriftOnTime
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (sigma lambda u : ℝ) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  (sigma*lambda) • intervalZero Theta u ω

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda

omit [MeasurableSpace H] in
theorem brownianScaledExtendedValue_of_mem (t : Icc a b) (ω : H × VectorPath a b ι) :
    brownianScaledExtendedValue hab sigma t.val ω = sigma • brownianValue t ω := by
  simp only [brownianScaledExtendedValue, projIcc_of_mem hab t.property, brownianValue]

omit [MeasurableSpace H] in
theorem continuous_brownianScaledExtendedValue (ω : H × VectorPath a b ι) :
    Continuous (fun u => brownianScaledExtendedValue hab sigma u ω) :=
  (ω.2.continuous.comp (continuous_projIcc (h := hab))).const_smul sigma

theorem measurable_brownianScaledExtendedValue :
    Measurable (fun p : ℝ × (H × VectorPath a b ι) => brownianScaledExtendedValue hab sigma p.1 p.2) := by
  exact (continuous_eval.measurable.comp
    (measurable_snd.snd.prodMk ((continuous_projIcc (h := hab)).measurable.comp measurable_fst))).const_smul sigma

theorem measurable_brownianScaledExtendedValue_fixed (u : ℝ) :
    Measurable (brownianScaledExtendedValue hab sigma u : H × VectorPath a b ι → EuclideanSpace ℝ ι) :=
  (measurable_brownianScaledExtendedValue hab sigma).comp (measurable_const.prodMk measurable_id)

include hTheta in
theorem measurable_brownianTiltedDriftOnTime :
    Measurable (fun p : ℝ × (H × VectorPath a b ι) => brownianTiltedDriftOnTime Theta sigma lambda p.1 p.2) :=
  (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)).const_smul (sigma*lambda)

omit [MeasurableSpace H] in
include hK hbound in
theorem brownianTiltedDriftOnTime_norm_le (u : ℝ) (ω : H × VectorPath a b ι) :
    ‖brownianTiltedDriftOnTime Theta sigma lambda u ω‖ ≤ |sigma*lambda| *K := by
  rw [brownianTiltedDriftOnTime, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (intervalZero_norm_le Theta hK hbound u ω) (abs_nonneg _)

include hTheta hK hbound in
theorem intervalIntegrable_brownianTiltedDriftOnTime (s t : ℝ) (ω : H × VectorPath a b ι) :
    IntervalIntegrable (fun u => brownianTiltedDriftOnTime Theta sigma lambda u ω) volume s t :=
  ((integrable_intervalZero Theta (measurable_process _ hab Theta hTheta) hK hbound ω).smul (sigma*lambda)).intervalIntegrable

include hTheta in
theorem measurable_brownianTiltedDriftIntegral (s t : ℝ) :
    Measurable (fun ω => ∫ u in s..t, brownianTiltedDriftOnTime Theta sigma lambda u ω) := by
  unfold intervalIntegral
  exact ((measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).stronglyMeasurable.integral_prod_left.measurable).sub
    ((measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).stronglyMeasurable.integral_prod_left.measurable)

theorem integrable_brownianTiltedDriftIntegral (s t : ℝ) :
    Integrable (fun ω => ∫ u in s..t, brownianTiltedDriftOnTime Theta sigma lambda u ω) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  apply (integrable_const (|sigma*lambda| *K*|t-s|)).mono'
    (measurable_brownianTiltedDriftIntegral hab Theta hTheta lambda sigma s t).aestronglyMeasurable
  exact Eventually.of_forall fun ω => intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u _ => brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω)

def tiltedDyadicGradientDrift (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), fderiv ℝ f (sigma • brownianValue (dyadicMeshTime s t hst n k.castSucc) ω)
    ((sigma*lambda) • (∫ u in (dyadicMeshTime s t hst n k.castSucc).val..(dyadicMeshTime s t hst n k.succ).val,
      intervalZero Theta u ω))

omit [MeasurableSpace H] in
theorem tiltedDyadicGradientDrift_eq_operator (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) :
    tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω =
      dyadicLeftOperatorIntegral
        (fun u => fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω))
        (fun u => brownianTiltedDriftOnTime Theta sigma lambda u ω) s.val t.val n := by
  unfold tiltedDyadicGradientDrift dyadicLeftOperatorIntegral
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have he := brownianScaledExtendedValue_of_mem hab sigma (dyadicMeshTime s t hst n k.castSucc) ω
  change brownianScaledExtendedValue hab sigma (dyadicMeshPoint s.val t.val n k.val) ω = _ at he
  dsimp only [dyadicMeshTime_coe, Fin.val_castSucc, Fin.val_succ]
  rw [he]
  simp only [brownianTiltedDriftOnTime, intervalIntegral.integral_smul]

variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integrable_tiltedDyadicGradientDrift (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (tiltedDyadicGradientDrift Theta lambda sigma f s t hst n) Q := by
  apply integrable_finsetSum
  intro k _
  simpa only [brownianTiltedDriftOnTime, intervalIntegral.integral_smul, brownianValue, Function.comp_def, Pi.smul_apply] using
    Channel.integrable_compactTest_fderiv_apply hf hc
    (((ContinuousMap.measurable_eval (dyadicMeshTime s t hst n k.castSucc)).comp measurable_snd).const_smul sigma)
    (integrable_brownianTiltedDriftIntegral hab μ Theta hTheta hK hbound lambda sigma _ _)

theorem integrable_tiltedTimeGradientDrift (s t : ℝ) :
    Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
      fderiv ℝ f (brownianScaledExtendedValue hab sigma p.1 p.2)
        (brownianTiltedDriftOnTime Theta sigma lambda p.1 p.2))
      ((volume.restrict (Icc s t)).prod Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  apply Channel.integrable_compactTest_fderiv_apply hf hc (measurable_brownianScaledExtendedValue hab sigma)
  apply (integrable_const (|sigma*lambda| *K)).mono'
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).aestronglyMeasurable
  exact Eventually.of_forall fun p => brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 p.2

theorem intervalIntegrable_integral_tiltedTimeGradientDrift {s t : ℝ} (hst : s ≤ t) :
    IntervalIntegrable (fun u => ∫ ω,
      fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
        (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂Q) volume s t := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  exact (integrable_tiltedTimeGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t).integral_prod_left

theorem integrable_tiltedGradientDrift_fixed (u : ℝ) :
    Integrable (fun ω => fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
      (brownianTiltedDriftOnTime Theta sigma lambda u ω)) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  apply Channel.integrable_compactTest_fderiv_apply hf hc (measurable_brownianScaledExtendedValue_fixed hab sigma u)
  apply (integrable_const (|sigma*lambda| *K)).mono'
    ((measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun ω => brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω

theorem integrable_tiltedLaplacian_fixed (u : ℝ) :
    Integrable (fun ω => Channel.compactTestLaplacian f
      (brownianScaledExtendedValue hab sigma u ω)) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  exact Channel.integrable_compactTestLaplacian_comp hf hc
    (measurable_brownianScaledExtendedValue_fixed hab sigma u)

theorem integral_tiltedTimeGradientDrift_swap {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, (∫ u in s..t, fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
      (brownianTiltedDriftOnTime Theta sigma lambda u ω)) ∂Q) =
    ∫ u in s..t, ∫ ω, fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
      (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have he := integral_integral_swap
    (f := fun u ω => fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
      (brownianTiltedDriftOnTime Theta sigma lambda u ω))
    (integrable_tiltedTimeGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t)
  simpa only [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc] using he.symm

theorem tendsto_integral_tiltedDyadicGradientDrift (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω ∂Q)
      atTop (𝓝 (∫ ω, (∫ u in s.val..t.val,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω)) ∂Q)) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply tendsto_integral_of_dominated_convergence (fun _ => C₁*(|sigma*lambda| *K*(t.val-s.val)))
  · intro n
    exact (integrable_tiltedDyadicGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [tiltedDyadicGradientDrift_eq_operator hab]
      apply (dyadicLeftOperatorIntegral_norm_le_of_intervalIntegrable
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω)
        hst n (fun _ _ => b₁ _)).trans
      apply mul_le_mul_of_nonneg_left _ h₁
      have he := intervalIntegral.integral_mono_on hst
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω).norm
        intervalIntegrable_const (fun u _ => brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he
  · exact Eventually.of_forall fun ω => by
      simp_rw [tiltedDyadicGradientDrift_eq_operator hab]
      exact tendsto_dyadicLeftOperatorIntegral_of_intervalIntegrable
        ((Channel.continuous_compactTest_fderiv hf).comp (continuous_brownianScaledExtendedValue hab sigma ω))
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω) hst

theorem tendsto_integral_tiltedDyadicGradientDrift_timeIntegral (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω ∂Q)
      atTop (𝓝 (∫ u in s.val..t.val, ∫ ω,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂Q)) := by
  rw [← integral_tiltedTimeGradientDrift_swap hab μ Theta hTheta hK hbound lambda sigma hf hc hst]
  exact tendsto_integral_tiltedDyadicGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst

theorem continuous_integral_tilted_laplacian :
    Continuous (fun u : ℝ => ∫ ω, Channel.compactTestLaplacian f
      (brownianScaledExtendedValue hab sigma u ω) ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply continuous_of_dominated (bound := fun _ : H × VectorPath a b ι => (Fintype.card ι:ℝ)*C₂)
  · intro u
    exact ((Channel.continuous_compactTestLaplacian hf).measurable.comp
      (measurable_brownianScaledExtendedValue_fixed hab sigma u)).aestronglyMeasurable
  · intro u
    exact Eventually.of_forall fun ω => (Channel.compactTestLaplacian_norm_le f _).trans
      (mul_le_mul_of_nonneg_left (b₂ _) (Nat.cast_nonneg _))
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => (Channel.continuous_compactTestLaplacian hf).comp
      (continuous_brownianScaledExtendedValue hab sigma ω)

omit hf hc in
def tiltedDyadicExpectedLaplacian (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) : ℝ :=
  dyadicMeshWidth s.val t.val n * ∑ k : Fin (2^n),
    ∫ ω, Channel.compactTestLaplacian f
      (sigma • brownianValue (dyadicMeshTime s t hst n k.castSucc) ω) ∂Q

omit hf hc in
theorem tiltedDyadicExpectedLaplacian_eq_riemann (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    tiltedDyadicExpectedLaplacian hab μ Theta hTheta hK hbound lambda sigma f s t hst n =
      dyadicLeftRiemannSum (fun u => ∫ ω, Channel.compactTestLaplacian f
        (brownianScaledExtendedValue hab sigma u ω) ∂Q) s.val t.val n := by
  unfold tiltedDyadicExpectedLaplacian dyadicLeftRiemannSum
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    have he := brownianScaledExtendedValue_of_mem hab sigma (dyadicMeshTime s t hst n k.castSucc) ω
    exact congrArg (Channel.compactTestLaplacian f) he.symm

theorem tendsto_tiltedDyadicExpectedLaplacian (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (tiltedDyadicExpectedLaplacian hab μ Theta hTheta hK hbound lambda sigma f s t hst)
      atTop (𝓝 (∫ u in s.val..t.val, ∫ ω, Channel.compactTestLaplacian f
        (brownianScaledExtendedValue hab sigma u ω) ∂Q)) := by
  change Tendsto (fun n => tiltedDyadicExpectedLaplacian hab μ Theta hTheta hK hbound lambda sigma f s t hst n) atTop _
  simp_rw [tiltedDyadicExpectedLaplacian_eq_riemann]
  exact tendsto_dyadicLeftRiemannSum
    (continuous_integral_tilted_laplacian hab μ Theta hTheta hK hbound lambda sigma hf hc) hst

end SqrtDiffusion.Diffusion
