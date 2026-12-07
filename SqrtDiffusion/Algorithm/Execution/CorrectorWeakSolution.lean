import SqrtDiffusion.Algorithm.Execution.CorrectorEndpointTilt
import SqrtDiffusion.Diffusion.BrownianCompensatedInitialLaw
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw

/-! # Literal corrector equation under its actual auxiliary tilt

Fixed algorithm parameters and measurable initial labels are retained. The noise
has Brownian future law relative to the original raw history. No simulator output
identification, posterior representation or pathwise uniqueness is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta

/-- The actual program reply along the canonical scaled coordinate process. -/
def correctorBaselineDrift (t : Icc 0 (correctorClock eta h)) (ω : Ω) : EuclideanSpace ℝ ι :=
  labelledCorrectorDrift hJ s h eta R z m stored score t ω (Y t ω)

/-- Literal compensated continuous driver; no exceptional-set modification. -/
def correctorNoisePath : Ω → VectorPath 0 (correctorClock eta h) ι :=
  brownianCompensatedPath horizon Θ hprog hK hbound 1

local notation "D" => correctorBaselineDrift hJ s h eta R z m stored score
local notation "W" => correctorNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore

include heta in
omit [MeasurableSpace H] in
/-- Exact normalization, also on the literal real-time zero extensions. -/
theorem correctorBaselineDrift_zeroExtension (u : ℝ) (ω : Ω) :
    intervalZero D u ω = Real.sqrt (2 * eta) • intervalZero Θ u ω := by
  by_cases hu : u ∈ Icc 0 (correctorClock eta h)
  · rw [show intervalZero D u ω = D ⟨u, hu⟩ ω from intervalZero_of_mem D ⟨u, hu⟩ ω,
      show intervalZero Θ u ω = Θ ⟨u, hu⟩ ω from intervalZero_of_mem Θ ⟨u, hu⟩ ω]
    exact (correctorBrownianCoefficient_recovers_drift hJ s h eta R z m stored score heta ⟨u, hu⟩ ω).symm
  · simp only [intervalZero_of_not_mem _ hu, smul_zero]

include heta hh hR hz hm hp hscore in
/-- Genuine pathwise Bochner integrability of the actual program drift. -/
theorem integrable_correctorBaselineDrift (ω : Ω) :
    Integrable (fun u => intervalZero D u ω) volume := by
  have hY : IsProgressive (brownianHistoryFiltration horizon) Y :=
    fun t => (isProgressive_brownianValue horizon t).const_smul (Real.sqrt (2 * eta))
  have hD := isProgressive_labelledCorrectorDrift hJ s h eta R z m stored score
    horizon hz hm hp hscore Y hY
  exact integrable_intervalZero D (measurable_process _ horizon D hD) hR
    (fun t ω => norm_labelledCorrectorDrift_le hJ s h eta R z m stored score
      heta hR t ω (Y t ω)) ω

/-- The exact integral equation retains the raw initial value on every path. -/
theorem correctorNoisePath_equation (ω : Ω) (t : Icc 0 (correctorClock eta h)) :
    Y t ω - Y ⟨0, le_rfl, horizon⟩ ω =
      Real.sqrt (2 * eta) • (W ω t - W ω ⟨0, le_rfl, horizon⟩) +
        ∫ u in Icc 0 t.val, intervalZero D u ω := by
  have he : (∫ u in Icc 0 t.val, intervalZero D u ω) =
      Real.sqrt (2 * eta) • ∫ u in Icc 0 t.val, intervalZero Θ u ω := by
    simp only [correctorBaselineDrift_zeroExtension hJ s h eta R z m stored score heta]
    exact integral_smul _ _
  have ht := brownianCompensatedPath_apply horizon Θ hprog hK hbound 1 ω t
  have h0 := brownianCompensatedPath_initial horizon Θ hprog hK hbound 1 ω
  change Y t ω - Y ⟨0, le_rfl, horizon⟩ ω =
    Real.sqrt (2 * eta) • (brownianCompensatedPath horizon Θ hprog hK hbound 1 ω t -
      brownianCompensatedPath horizon Θ hprog hK hbound 1 ω ⟨0, le_rfl, horizon⟩) + _
  rw [ht, h0, he]
  simp only [one_smul, correctorBrownianBaseline, brownianValue, smul_sub]
  abel

/-- The actual scaled coordinate process is progressive in the original raw history. -/
theorem isProgressive_correctorBrownianBaseline :
    IsProgressive (brownianHistoryFiltration horizon) Y :=
  fun t => (isProgressive_brownianValue horizon t).const_smul (Real.sqrt (2 * eta))

/-- Raw-history adaptedness of the continuous driver. -/
theorem stronglyAdapted_correctorNoisePath :
    StronglyAdapted (brownianHistoryFiltration horizon) (fun t ω => W ω t) :=
  stronglyAdapted_brownianCompensatedPath horizon Θ hprog hK hbound 1

/-- Joint original-label and driver law under the actual corrector tilt. -/
theorem correctorNoisePath_joint_label_law (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ).map (fun ω => (ω.1, W ω)) = μ.prod (vectorPathLaw horizon ι) :=
  brownianCompensatedPath_joint_label_law horizon μ Θ hprog hK hbound 1

/-- Brownian future independence from every event in the original raw history.
No normalization by event mass is used, including null events. -/
theorem correctorNoisePath_restricted_future_law
    (μ : Measure H) [IsProbabilityMeasure μ] (cut : Icc 0 (correctorClock eta h))
    (A : Set Ω) (hA : MeasurableSet[brownianHistoryFiltration horizon cut] A) :
    ((Q μ).restrict A).map (fun ω => vectorFuture cut.property.1 cut.property.2 (W ω)) =
      Q μ A • vectorPathLaw cut.property.2 ι :=
  brownianCompensatedPath_restricted_future_law horizon μ Θ hprog hK hbound 1 cut A hA

/-- Zero start is almost sure under the tilt, not a property of all raw paths. -/
theorem correctorBrownianBaseline_initial_ae (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂Q μ, Y ⟨0, le_rfl, horizon⟩ ω = 0 := by
  have hzero : ∀ᵐ ω ∂μ.prod (vectorPathLaw horizon ι), ω.2 ⟨0, le_rfl, horizon⟩ = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) horizon)
  have hac := (correctorAuxiliaryTilt_equivalent hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ).1
  filter_upwards [hac.ae_le hzero] with ω hω
  simp only [correctorBrownianBaseline, brownianValue, hω, smul_zero]

end SqrtDiffusion.Algorithm.Execution
