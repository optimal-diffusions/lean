import SqrtDiffusion.Diffusion.BrownianCompensatedIncrementIdentification
import SqrtDiffusion.Diffusion.BrownianCompensatedPathDetermination
import SqrtDiffusion.Diffusion.BrownianCompensatedObservationLaw

/-! # Actual bounded compensated-path marginal law

The genuine coefficient approximation supplier, literal finite observation laws,
actual-law convergence and continuous-path determination identify the marginal
law of the actual compensated path. No finite-law or convergence premise remains.
This does not assert independence from labels or Brownian status relative to the
original filtration, nor a forward entropy identity or localization.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- The actual terminal tilt gives the actual compensated increment vector its
original Brownian law, for every finite family of observation times. -/
theorem brownianCompensatedIncrement_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (M : ℕ) (obs : Fin (M+1) → Icc a b) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (fun ω => fun j : Fin M => brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω))) =
    (vectorPathLaw hab ι).map (fun w => fun j : Fin M => w (obs j.succ) - w (obs j.castSucc)) := by
  obtain ⟨N, times, coeff, ht, hfirst, _, hc, hcb, _, hL2⟩ :=
    exists_brownianPredictableApproximation hab μ Theta hTheta hK hbound
  apply brownianCompensatedIncrement_law_of_finite_laws hab μ Theta hTheta hK hbound
    N times ht coeff hc hcb hfirst hL2 lambda M obs
  intro n
  let D := fun (r : Icc a b) ω => ∫ u in Icc a r.val, brownianPredictableField (times n) (coeff n) u ω
  let T := fun (v : Fin (M+1) → EuclideanSpace ℝ ι) (j : Fin M) => v j.succ - v j.castSucc
  have hT : Measurable T := Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)
  have hD (r : Icc a b) : Measurable (D r) :=
    (measurable_brownianPredictableField hab (times n) (coeff n) (hc n)).stronglyMeasurable.integral_prod_left.measurable
  have hB (r : Icc a b) : Measurable (brownianValue (H:=H) (ι:=ι) r) :=
    (measurable_brownianValue_at hab (s:=r) (t:=r) le_rfl).mono ((brownianHistoryFiltration hab).le r) le_rfl
  have hY : Measurable (fun ω q => brownianValue (obs q) ω-lambda • D (obs q) ω) :=
    Measurable.of_eval fun q => (hB _).sub ((hD _).const_smul lambda)
  have hY0 : Measurable (fun ω q => brownianValue (obs q) ω) := Measurable.of_eval fun q => hB _
  have h := congrArg (Measure.map T)
    (brownianPredictableExponential_compensated_observationLaw hab μ (times n) (ht n) (coeff n) (hc n) lambda obs)
  rw [Measure.map_map hT hY, Measure.map_map hT hY0] at h
  have he (ω : H × VectorPath a b ι) (j : Fin M) :
      (brownianValue (obs j.succ) ω-lambda • D (obs j.succ) ω) -
        (brownianValue (obs j.castSucc) ω-lambda • D (obs j.castSucc) ω) =
      brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        (D (obs j.succ) ω-D (obs j.castSucc) ω) := by
    simp only [brownianIncrement, smul_sub]
    abel
  simp only [Function.comp_def, T, he] at h
  have hW : Measurable (fun w : VectorPath a b ι => fun j : Fin M =>
      w (obs j.succ)-w (obs j.castSucc)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hz := (Measure.map_map (μ:=μ.prod (vectorPathLaw hab ι)) hW measurable_snd).symm
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at hz
  exact h.trans hz

/-- The actual continuous compensated path has the constructed Brownian marginal
path law under the actual bounded exponential tilt. No finite-law premise remains. -/
theorem brownianCompensatedPath_law
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (brownianCompensatedPath hab Theta hTheta hK hbound lambda) = vectorPathLaw hab ι := by
  apply brownianCompensatedPath_law_of_grid_increments hab μ Theta hTheta hK hbound lambda
  intro M obs _ _
  have he (ω : H × VectorPath a b ι) (j : Fin M) :
      brownianCompensatedPath hab Theta hTheta hK hbound lambda ω (obs j.succ) -
        brownianCompensatedPath hab Theta hTheta hK hbound lambda ω (obs j.castSucc) =
      brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω)) := by
    simp only [brownianCompensatedPath_apply, brownianIncrement, smul_sub]
    abel
  simpa only [he] using brownianCompensatedIncrement_law hab μ Theta hTheta hK hbound lambda M obs

end SqrtDiffusion.Diffusion
