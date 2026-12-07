import SqrtDiffusion.Diffusion.FilteredEndpointTiltedMeasure

/-! Actual bounded spacetime approximation transport to the actual endpoint
exponential tilt. Target convergence and absolute continuity are derived. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal

private theorem integral_tendsto_zero_of_ac_bounded
    {X : Type*} [MeasurableSpace X] (P R : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure R] (hRP : R≪P)
    (f : ℕ → X → ℝ) (hf : ∀ n,Measurable (f n))
    (M : ℝ) (hnn : ∀ n x,0≤f n x) (hbound : ∀ n x,f n x≤M)
    (hconv : Tendsto (fun n => ∫ x,f n x ∂P) atTop (𝓝 (0:ℝ))) :
    Tendsto (fun n => ∫ x,f n x ∂R) atTop (𝓝 (0:ℝ)) := by
  have hiP n : Integrable (f n) P := Integrable.of_bound (hf n).aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hnn n x)]; exact hbound n x)
  have he n : eLpNorm (f n) 1 P=ENNReal.ofReal (∫ x,f n x ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hiP n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hiP n)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => Real.norm_of_nonneg (hnn n x)
  have hp : TendstoInMeasure P f atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have hsub n : (f n-fun _ : X => (0:ℝ))=f n := by
      funext x
      exact sub_zero (f n x)
    simpa only [hsub,he,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv
  have hr : TendstoInMeasure R f atTop (fun _ => (0:ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).aestronglyMeasurable)).2
    intro ns hns
    obtain ⟨ms,hms,hm⟩ := (hp.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms,hms,hRP.ae_le hm⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,_hms,hm⟩ := (hr.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  have ht := tendsto_integral_of_dominated_convergence (fun _ : X => M)
    (fun n => (hf _).aestronglyMeasurable) (integrable_const M)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hnn _ x)]
      exact hbound _ x) hm
  simpa only [integral_zero] using ht

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- The actual tilted spacetime measure is absolutely continuous with respect
to the original spacetime measure, including a singleton time interval. -/
theorem filteredEndpointTilted_spacetime_absolutelyContinuous
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    (volume.restrict (Icc a b)).prod (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda) ≪
      (volume.restrict (Icc a b)).prod Q := by
  let : IsProbabilityMeasure Q := hB.probability
  let : IsProbabilityMeasure (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda) :=
    isProbabilityMeasure_filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda
  exact Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.refl _)
    (filteredEndpointTiltedMeasure_equivalent hB Theta hTheta hK hb lambda).1

/-- Actual bounded finite fields converge in spacetime L2 under the actual
endpoint tilt whenever they converge under the original law. No target
convergence, density, or absolute-continuity premise is supplied. -/
theorem tendsto_integral_filteredField_sq_endpointTilt
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hc : ∀ n j,Measurable[F (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j omega,‖coeff n j omega‖≤K)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0:ℝ))) (lambda : ℝ) :
    Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod
          (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda))) atTop (𝓝 (0:ℝ)) := by
  let : IsProbabilityMeasure Q := hB.probability
  let : IsProbabilityMeasure (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda) :=
    isProbabilityMeasure_filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda
  let error := fun n (p : ℝ × Ω) =>
    ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
  have hmeas n : Measurable (error n) :=
    (((measurable_filteredPredictableField (times n) (coeff n) (hc n)).sub
      (measurable_intervalZero Theta (measurable_process F hab Theta hTheta))).norm).pow_const 2
  apply integral_tendsto_zero_of_ac_bounded
    ((volume.restrict (Icc a b)).prod Q)
    ((volume.restrict (Icc a b)).prod (filteredEndpointTiltedMeasure hB Theta hTheta hK hb lambda))
    (filteredEndpointTilted_spacetime_absolutelyContinuous hB Theta hTheta hK hb lambda)
    error hmeas (4*K^2) (fun _ _ => sq_nonneg _) _ hL2
  intro n p
  have hfield := norm_filteredPredictableField_le (times n) (htimes n) (coeff n) K hK (hcb n) p.1 p.2
  have htarget := intervalZero_norm_le Theta hK hb p.1 p.2
  have hd := norm_sub_le (filteredPredictableField (times n) (coeff n) p.1 p.2)
    (intervalZero Theta p.1 p.2)
  dsimp [error]
  nlinarith [norm_nonneg (filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2)]

end SqrtDiffusion.Diffusion
