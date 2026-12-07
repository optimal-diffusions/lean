import SqrtDiffusion.Diffusion.BrownianEndpointTiltedMeasure
import SqrtDiffusion.Probability.TotalVariationDensity

/-! Actual finite exponential tilts converge to the constructed endpoint tilt in the
repository's probability total-variation convention (one half of the density L1 distance).
The coefficient approximation premise concerns the original labelled path law; no
compensated-process or Brownian-law identification is assumed here. -/

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)

/-- The literal finite predictable exponential tilt is a probability measure. -/
theorem isProbabilityMeasure_brownianPredictableExponentialTilt {N : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (coeff : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hcoeff : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (coeff j)) :
    IsProbabilityMeasure ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times coeff lambda (Fin.last N) ω))) := by
  have hf := brownianPredictableExponential_mass hab μ times htimes coeff hcoeff lambda (Fin.last N)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.1
      (Eventually.of_forall fun ω => (Real.exp_pos _).le), hf.2]
  exact ENNReal.ofReal_one

/-- Exact half-L1 formula for the actual finite and endpoint exponential tilts. -/
theorem totalVariation_brownianPredictableExponential_eq {N : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (coeff : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hcoeff : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (coeff j)) :
    let _ := isProbabilityMeasure_brownianPredictableExponentialTilt hab μ lambda times htimes coeff hcoeff
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    totalVariationDistance
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times coeff lambda (Fin.last N) ω)))
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) =
    (∫ ω, |brownianPredictableExponential times coeff lambda (Fin.last N) ω -
      brownianEndpointExponential hab μ Theta hTheta hK hbound lambda ω|
      ∂μ.prod (vectorPathLaw hab ι)) / 2 := by
  dsimp only
  let P := μ.prod (vectorPathLaw hab ι)
  let f := brownianPredictableExponential times coeff lambda (Fin.last N)
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  have hf := brownianPredictableExponential_mass hab μ times htimes coeff hcoeff lambda (Fin.last N)
  have hZ := brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianPredictableExponentialTilt hab μ lambda times htimes coeff hcoeff
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  rw [totalVariationDistance_eq_integral_abs _ _ P
    (withDensity_absolutelyContinuous _ _)
    (brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda).1]
  apply congrArg (fun x : ℝ => x / 2)
  apply integral_congr_ae
  have hr := Measure.rnDeriv_withDensity₀ P hf.1.aemeasurable.ennreal_ofReal
  have hs := Measure.rnDeriv_withDensity₀ P hZ.1.aemeasurable.ennreal_ofReal
  filter_upwards [hr, hs] with ω hrω hsω
  change (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).rnDeriv P ω = _ at hsω
  rw [hrω, hsω,
    ENNReal.toReal_ofReal (brownianPredictableExponential_pos times coeff lambda (Fin.last N) ω).le,
    ENNReal.toReal_ofReal (show 0 ≤ brownianEndpointExponential hab μ Theta hTheta hK hbound lambda ω
      from (Real.exp_pos _).le)]

/-- A genuine bounded predictable coefficient approximation gives total-variation
convergence of its literal finite tilted laws to the constructed endpoint tilted law.
Repeated grid nodes, zero-length intervals, and arbitrary real exponents are allowed. -/
theorem tendsto_totalVariation_brownianPredictableExponential
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (coeff n j))
    (hcoeffbound : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × (H × VectorPath a b ι),
      ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
        intervalZero Theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))))
      atTop (𝓝 (0 : ℝ))) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    Tendsto (fun n =>
      let _ := isProbabilityMeasure_brownianPredictableExponentialTilt hab μ lambda
        (times n) (htimes n) (coeff n) (hcoeff n)
      totalVariationDistance
        ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
          (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω)))
        (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda))
      atTop (𝓝 (0 : ℝ)) := by
  dsimp only
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let P := μ.prod (vectorPathLaw hab ι)
  let f := fun n => brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n))
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  have hZ := tendstoInMeasure_brownianEndpointExponential hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcoeffbound hL2 lambda
  have hm := brownianPredictableExponential_limit_mass hab μ N times htimes coeff hcoeff
    lambda K hK hcoeffbound hfirst (fun n => Fin.last (N n)) _ hZ
  have hf (n : ℕ) : Integrable (f n) P :=
    (brownianPredictableExponential_mass hab μ (times n) (htimes n) (coeff n) (hcoeff n)
      lambda (Fin.last (N n))).1
  have he (n : ℕ) : (eLpNorm (f n - Z) 1 P).toReal =
      ∫ ω, |f n ω - Z ω| ∂P := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hf n).sub hm.1).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hf n).sub hm.1),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    rfl
  have hi : Tendsto (fun n => ∫ ω, |f n ω - Z ω| ∂P) atTop (𝓝 (0 : ℝ)) := by
    have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hm.2.1
    change Tendsto (fun n => (eLpNorm (f n - Z) 1 P).toReal) atTop (𝓝 (0 : ℝ)) at ht
    simpa only [he] using ht
  have heq (n : ℕ) := totalVariation_brownianPredictableExponential_eq hab μ Theta hTheta
    hK hbound lambda (times n) (htimes n) (coeff n) (hcoeff n)
  simpa only [heq, zero_div] using hi.div_const 2

end SqrtDiffusion.Diffusion
