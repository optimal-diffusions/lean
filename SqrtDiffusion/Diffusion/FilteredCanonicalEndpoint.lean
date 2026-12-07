import SqrtDiffusion.Diffusion.FilteredReciprocalDensity

/-! Compatibility of the actual filtered construction with the existing
canonical Wiener construction. Representative equality is derived from one
shared actual predictable approximation. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The canonical coordinate is Brownian relative to its entire labelled
prefix filtration under the original product Wiener measure. -/
theorem isFilteredBrownianPath_canonical (hab : a≤b) (mu : Measure H) [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath hab (brownianHistoryFiltration hab)
      (mu.prod (vectorPathLaw hab ι)) Prod.snd := by
  have hp : IsProgressive (brownianHistoryFiltration (H := H) (ι := ι) hab)
      (fun _ _ => (0 : EuclideanSpace ℝ ι)) := fun _ => measurable_const
  have hb : ∀ (t : Icc a b) (omega : H × VectorPath a b ι),‖(0 : EuclideanSpace ℝ ι)‖≤0 :=
    fun _ _ => by simp only [norm_zero,le_refl]
  have hm : brownianEndpointTiltedMeasure hab mu (fun _ _ => (0 : EuclideanSpace ℝ ι)) hp le_rfl hb 0 =
      mu.prod (vectorPathLaw hab ι) := by
    simp [brownianEndpointTiltedMeasure,brownianEndpointExponential]
  have hw : brownianCompensatedPath hab (fun _ _ => (0 : EuclideanSpace ℝ ι)) hp le_rfl hb 0 =
      (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) := by
    funext omega
    apply ContinuousMap.ext
    intro t
    change omega.2 t-(0 : ℝ) • _ = omega.2 t
    simp only [zero_smul,sub_zero]
  have h := isFilteredBrownianPath_compensated hab mu (fun _ _ => (0 : EuclideanSpace ℝ ι)) hp le_rfl hb 0
  rw [hm,hw] at h
  exact h

/-- The two actual terminal exponentials agree almost everywhere on the
canonical carrier. Their independently chosen Ito representatives are matched
by the same genuine finite predictable approximation and uniqueness in measure. -/
theorem filteredEndpointExponential_canonical
    (hab : a≤b) (mu : Measure H) [IsProbabilityMeasure mu]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    filteredEndpointExponential (isFilteredBrownianPath_canonical (ι := ι) hab mu)
      Theta hTheta hK hb lambda =ᵐ[mu.prod (vectorPathLaw hab ι)]
      brownianEndpointExponential hab mu Theta hTheta hK hb lambda := by
  obtain ⟨N,times,coeff,hmono,_hfirst,_hlast,hmeas,hbounds,_hint,hL2⟩ :=
    exists_brownianPredictableApproximation hab mu Theta hTheta hK hb
  have hf := tendstoInMeasure_filteredEndpointExponential
    (isFilteredBrownianPath_canonical (ι := ι) hab mu) Theta hTheta hK hb
    N times hmono coeff hmeas hbounds hL2 lambda
  have hg := tendstoInMeasure_brownianEndpointExponential hab mu Theta hTheta hK hb
    N times hmono coeff hmeas hbounds hL2 lambda
  exact tendstoInMeasure_ae_unique hf hg

/-- Consequently the actual filtered endpoint tilt on canonical Wiener space
is the already defined canonical endpoint tilt, as a measure. -/
theorem filteredEndpointTiltedMeasure_canonical
    (hab : a≤b) (mu : Measure H) [IsProbabilityMeasure mu]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K) (lambda : ℝ) :
    filteredEndpointTiltedMeasure (isFilteredBrownianPath_canonical (ι := ι) hab mu)
      Theta hTheta hK hb lambda = brownianEndpointTiltedMeasure hab mu Theta hTheta hK hb lambda := by
  apply withDensity_congr_ae
  exact (filteredEndpointExponential_canonical hab mu Theta hTheta hK hb lambda).fun_comp ENNReal.ofReal

end SqrtDiffusion.Diffusion
