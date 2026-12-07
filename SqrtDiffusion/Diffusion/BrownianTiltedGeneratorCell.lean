import SqrtDiffusion.Diffusion.BrownianTiltedHessianCorrection
import SqrtDiffusion.Diffusion.BrownianCompensatedContractions
import SqrtDiffusion.Channel.CompactTestIntegrability

/-! # Actual tilted finite-cell Taylor expectation, retaining the raw start -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "X" => brownianCompensatedPath hab Theta hTheta hK hbound lambda
local notation "Y" => (fun (t : Icc a b) (ω : H × VectorPath a b ι) => sigma • brownianValue t ω)

private theorem measurable_scaledValue (t : Icc a b) : Measurable (Y t) :=
  ((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma

variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

private theorem tilted_gradient_compensated {s t : Icc a b} (hst : s ≤ t) :
    Integrable (fun ω => fderiv ℝ f (Y s ω) (X ω t-X ω s)) Q ∧
      (∫ ω, fderiv ℝ f (Y s ω) (X ω t-X ω s) ∂Q) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := Channel.compactTest_bounds hf hc
  let F := fun p : H × VectorPath a s.val ι => fderiv ℝ f (sigma • p.2 ⟨s.val,s.2.1,le_rfl⟩)
  exact brownianCompensatedPath_prefix_linearMap hab μ Theta hTheta hK hbound lambda hst F
    ((Channel.continuous_compactTest_fderiv hf).measurable.comp
      (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul sigma)) (fun p => hb _)

private theorem tilted_hessian_compensated {s t : Icc a b} (hst : s ≤ t) :
    Integrable (fun ω => fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s)) Q ∧
      (∫ ω, fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s) ∂Q) =
        (t.val-s.val)*(∫ ω, Channel.compactTestLaplacian f (Y s ω) ∂Q) := by
  obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := Channel.compactTest_bounds hf hc
  let F := fun p : H × VectorPath a s.val ι => fderiv ℝ (fderiv ℝ f) (sigma • p.2 ⟨s.val,s.2.1,le_rfl⟩)
  have he := brownianCompensatedPath_prefix_bilinearMap hab μ Theta hTheta hK hbound lambda hst F
    ((Channel.continuous_compactTest_hessian hf).measurable.comp
      (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul sigma)) (fun p => hb _)
  change Integrable (fun ω => fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s)) Q ∧
    (∫ ω, fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s) ∂Q) =
      (t.val-s.val)*(∫ ω, ∑ i, fderiv ℝ (fderiv ℝ f) (Y s ω)
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i) ∂Q) at he
  simpa only [Channel.compactTest_hessian_trace] using he

omit hf hc in
def tiltedGeneratorCellError (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b)
    (ω : H × VectorPath a b ι) : ℝ :=
  (sigma^2/2)*tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f Y s t ω +
    Channel.compactTestTaylorRemainder f (Y s ω) (sigma • brownianVectorIncrement s t ω)

omit hf hc in
theorem tiltedGeneratorCell_identity (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (ω : H × VectorPath a b ι) :
    f (Y t ω)-f (Y s ω) =
      fderiv ℝ f (Y s ω) ((sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) +
      sigma*fderiv ℝ f (Y s ω) (X ω t-X ω s) +
      (sigma^2/2)*fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s) +
      tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f s t ω := by
  have hd := congrArg (fun v => fderiv ℝ f (Y s ω) (sigma • v))
    (brownianVectorIncrement_eq_compensated_add_integral hab Theta hTheta hK hbound lambda s t ω)
  simp only [smul_add,map_add,map_smul,smul_eq_mul,smul_smul] at hd
  have he : Y s ω + sigma • brownianVectorIncrement s t ω = Y t ω := by
    simp only [brownianVectorIncrement,brownianValue,smul_sub]; abel
  dsimp only [tiltedGeneratorCellError,tiltedHessianCellCorrection,Channel.compactTestTaylorRemainder]
  rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul]
  nlinarith [hd]

theorem integrable_tiltedGeneratorDriftCell {s t : Icc a b} (hst : s ≤ t) :
    Integrable (fun ω => fderiv ℝ f (Y s ω)
      ((sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω))) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hi := ((memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).integrable (by norm_num)).sub
    ((memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda s t).integrable (by norm_num))
  have he : (fun ω => (sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) =
      fun ω => sigma • (brownianVectorIncrement s t ω-(X ω t-X ω s)) := by
    funext ω
    rw [brownianVectorIncrement_eq_compensated_add_integral hab Theta hTheta hK hbound lambda]
    simp only [add_sub_cancel_left,smul_smul]
  have hiD : Integrable (fun ω => (sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) Q := by
    rw [he]
    exact hi.smul sigma
  exact Channel.integrable_compactTest_fderiv_apply hf hc (measurable_scaledValue sigma s) hiD

theorem integrable_tiltedGeneratorCellError {s t : Icc a b} (hst : s ≤ t) :
    Integrable (tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f s t) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hv := ((memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).const_smul sigma).mono_exponent
    (by norm_num : (2:ℝ≥0∞)≤4)
  obtain ⟨C,_,hb⟩ := Channel.compactTestTaylorRemainder_global_bound hf hc
  have hR : Integrable (fun ω => Channel.compactTestTaylorRemainder f (Y s ω) (sigma • brownianVectorIncrement s t ω)) Q := by
    have hm := (Channel.continuous_compactTestTaylorRemainder hf).measurable.comp
      ((measurable_scaledValue (H := H) (ι := ι) sigma s).prodMk ((measurable_brownianVectorIncrement s t).const_smul sigma))
    apply ((hv.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul C).mono' hm.aestronglyMeasurable
    filter_upwards [] with ω
    exact hb _ _
  exact ((integrable_tiltedHessianCellCorrection hab μ Theta hTheta hK hbound lambda hf hc Y
    (measurable_scaledValue sigma) hst).const_mul (sigma^2/2)).add hR

theorem integral_tiltedGeneratorCell {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, f (Y t ω) ∂Q)-(∫ ω, f (Y s ω) ∂Q) =
      (∫ ω, fderiv ℝ f (Y s ω) ((sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) ∂Q) +
      (sigma^2/2)*(t.val-s.val)*(∫ ω, Channel.compactTestLaplacian f (Y s ω) ∂Q) +
      (∫ ω, tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f s t ω ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hi (u : Icc a b) := Channel.integrable_compactTest_comp (μ := Q) hf hc (measurable_scaledValue sigma u)
  have hA := integrable_tiltedGeneratorDriftCell hab μ Theta hTheta hK hbound lambda sigma hf hc hst
  have hB := tilted_gradient_compensated hab μ Theta hTheta hK hbound lambda sigma hf hc hst
  have hH := tilted_hessian_compensated hab μ Theta hTheta hK hbound lambda sigma hf hc hst
  have hR := integrable_tiltedGeneratorCellError hab μ Theta hTheta hK hbound lambda sigma hf hc hst
  rw [← integral_sub (hi t) (hi s)]
  rw [integral_congr_ae (Eventually.of_forall (tiltedGeneratorCell_identity hab Theta hTheta hK hbound lambda sigma f s t))]
  have hAB : Integrable (fun ω => fderiv ℝ f (Y s ω) ((sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) +
      sigma*fderiv ℝ f (Y s ω) (X ω t-X ω s)) Q := hA.add (hB.1.const_mul sigma)
  have hABH : Integrable (fun ω => fderiv ℝ f (Y s ω) ((sigma*lambda) • (∫ u in s.val..t.val, intervalZero Theta u ω)) +
      sigma*fderiv ℝ f (Y s ω) (X ω t-X ω s) +
      (sigma^2/2)*fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s)) Q :=
    hAB.add (hH.1.const_mul (sigma^2/2))
  rw [integral_add hABH hR,integral_add hAB (hH.1.const_mul (sigma^2/2)),
    integral_add hA (hB.1.const_mul sigma),integral_const_mul,integral_const_mul,hB.2,hH.2]
  ring


omit hf hc in
def tiltedGeneratorMeshError (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f
    (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω

theorem integrable_tiltedGeneratorMeshError (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n) Q := by
  apply integrable_finsetSum
  intro k _
  exact integrable_tiltedGeneratorCellError hab μ Theta hTheta hK hbound lambda sigma hf hc
    (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))

theorem tendsto_integral_tiltedGeneratorMeshError (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q)
      atTop (𝓝 0) := by
  have hsig : 0 ≤ sigma^2/2 := by positivity
  have hb (n : ℕ) (ω : H × VectorPath a b ι) :
      ‖tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω‖ ≤
        (sigma^2/2)*tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f Y s t hst n ω +
        scaledBrownianDyadicTaylorNorm f sigma Y s t hst n ω := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k : Fin (2^n), ((sigma^2/2)*|tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f Y
          (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω| +
          |Channel.compactTestTaylorRemainder f (Y (dyadicMeshTime s t hst n k.castSucc) ω)
            (sigma • brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)|) := by
        apply Finset.sum_le_sum
        intro k _
        have he := abs_add_le ((sigma^2/2)*tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f Y
            (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)
            (Channel.compactTestTaylorRemainder f (Y (dyadicMeshTime s t hst n k.castSucc) ω)
              (sigma • brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω))
        rw [abs_mul,abs_of_nonneg hsig] at he
        exact he
      _ = _ := by simp only [tiltedDyadicHessianCorrectionNorm,scaledBrownianDyadicTaylorNorm,Finset.sum_add_distrib,Finset.mul_sum]
  have hiH (n : ℕ) := integrable_tiltedDyadicHessianCorrectionNorm hab μ Theta hTheta hK hbound lambda hf hc Y (measurable_scaledValue sigma) s t hst n
  have hiR (n : ℕ) := integrable_scaledBrownianDyadicTaylorNorm hab μ Theta hTheta hK hbound lambda sigma hf hc Y (measurable_scaledValue sigma) s t hst n
  have hu (n : ℕ) : ‖∫ ω, tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q‖ ≤
      (sigma^2/2)*(∫ ω, tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f Y s t hst n ω ∂Q) +
      (∫ ω, scaledBrownianDyadicTaylorNorm f sigma Y s t hst n ω ∂Q) := by
    apply (norm_integral_le_integral_norm _).trans
    have he := integral_mono (integrable_tiltedGeneratorMeshError hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst n).norm
      (((hiH n).const_mul (sigma^2/2)).add (hiR n)) (hb n)
    simp only [Pi.add_apply] at he
    rwa [integral_add ((hiH n).const_mul (sigma^2/2)) (hiR n),integral_const_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hu
  have hH := tendsto_integral_tiltedDyadicHessianCorrectionNorm hab μ Theta hTheta hK hbound lambda hf hc Y (measurable_scaledValue sigma) s t hst
  have hR := tendsto_integral_scaledBrownianDyadicTaylorNorm hab μ Theta hTheta hK hbound lambda sigma hf hc Y (measurable_scaledValue sigma) s t hst
  simpa only [mul_zero,zero_add] using (hH.const_mul (sigma^2/2)).add hR

end SqrtDiffusion.Diffusion
