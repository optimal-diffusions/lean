import SqrtDiffusion.Algorithm.Execution.CorrectorDriftProgressive
import SqrtDiffusion.Diffusion.BrownianEndpointForwardKL

/-! # Actual corrector coefficient and its auxiliary terminal tilt

The literal program coefficient supplies every progressive/bounded hypothesis.
These are auxiliary path-measure entropy statements, not simulator-law or
pairwise drift-comparison identities. Schedule parameters remain fixed.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set InformationTheory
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

/-- The constructed terminal tilt of the literal, normalized corrector program
along the canonical Brownian baseline, with every original label retained. -/
def correctorAuxiliaryTilt (μ : Measure H) [IsProbabilityMeasure μ] : Measure Ω :=
  brownianEndpointTiltedMeasure horizon μ Θ hprog hK hbound 1

/-- Unit mass follows from the proved bounded progressive exponential theorem. -/
theorem isProbabilityMeasure_correctorAuxiliaryTilt
    (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (correctorAuxiliaryTilt hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore μ) :=
  isProbabilityMeasure_brownianEndpointTiltedMeasure horizon μ Θ hprog hK hbound 1

/-- Both absolute-continuity directions on the same full labelled path space. -/
theorem correctorAuxiliaryTilt_equivalent (μ : Measure H) [IsProbabilityMeasure μ] :
    (correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ ≪
      μ.prod (vectorPathLaw horizon ι)) ∧
    (μ.prod (vectorPathLaw horizon ι) ≪
      correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ) :=
  brownianEndpointTiltedMeasure_equivalent horizon μ Θ hprog hK hbound 1

include heta hh hR hz hm hp hscore in
/-- Exact noise normalization in the pointwise energy bound. -/
theorem correctorBrownianCoefficient_energy_bound (ω : Ω) :
    0 ≤ brownianFieldEnergy (intervalZero Θ) ω ∧
      brownianFieldEnergy (intervalZero Θ) ω ≤ R ^ 2 * correctorClock eta h / (2 * eta) := by
  have hmeas := measurable_intervalZero Θ (measurable_process _ horizon Θ hprog)
  have hb := brownianFieldEnergy_bounds horizon (intervalZero Θ) hmeas
    (R / Real.sqrt (2 * eta)) hK
    (fun u _ ω => intervalZero_norm_le Θ hK hbound u ω) ω
  have hc : (R / Real.sqrt (2 * eta)) ^ 2 * (correctorClock eta h - 0) =
      R ^ 2 * correctorClock eta h / (2 * eta) := by
    rw [div_pow,Real.sq_sqrt (by positivity),sub_zero]
    ring
  simpa only [hc] using hb

/-- Genuine log-likelihood integrability and both entropy identities. The
forward identity averages energy under Q; the reverse identity under P. -/
theorem correctorAuxiliaryTilt_entropy (μ : Measure H) [IsProbabilityMeasure μ] :
    let P := μ.prod (vectorPathLaw horizon ι)
    let Q := correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
    let V := brownianFieldEnergy (intervalZero Θ)
    (Integrable (llr Q P) Q ∧ klDiv Q P = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, V ω ∂Q)) ∧
    (Integrable (llr P Q) P ∧ klDiv P Q = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, V ω ∂P)) := by
  constructor
  · simpa only [correctorAuxiliaryTilt,one_pow] using
      brownianEndpointTiltedMeasure_forward_kl horizon μ Θ hprog hK hbound 1
  · simpa only [correctorAuxiliaryTilt,one_pow] using
      brownianEndpointTiltedMeasure_reverse_kl horizon μ Θ hprog hK hbound 1

/-- Uniform auxiliary entropy bounds with the exact diffusion factor 1/(4 eta).
There is no score-accuracy, continuity, or extra moment premise. -/
theorem correctorAuxiliaryTilt_entropy_le (μ : Measure H) [IsProbabilityMeasure μ] :
    let P := μ.prod (vectorPathLaw horizon ι)
    let Q := correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
    klDiv Q P ≤ ENNReal.ofReal (R ^ 2 * correctorClock eta h / (4 * eta)) ∧
      klDiv P Q ≤ ENNReal.ofReal (R ^ 2 * correctorClock eta h / (4 * eta)) := by
  let P := μ.prod (vectorPathLaw horizon ι)
  let Q := correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
  let V := brownianFieldEnergy (intervalZero Θ)
  let C := R ^ 2 * correctorClock eta h / (2 * eta)
  let := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
  have hmeas := measurable_intervalZero Θ (measurable_process _ horizon Θ hprog)
  have hiP : Integrable V P := integrable_brownianFieldEnergy horizon μ _ hmeas
    (R / Real.sqrt (2 * eta)) hK (fun u _ ω => intervalZero_norm_le Θ hK hbound u ω)
  have hiQ : Integrable V Q :=
    (brownianEndpointTiltedMeasure_score horizon μ Θ hprog hK hbound 1).2.1
  have hb (ω : Ω) : V ω ≤ C :=
    (correctorBrownianCoefficient_energy_bound hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore ω).2
  have hP : (∫ ω, V ω ∂P) ≤ C := by
    calc
      _ ≤ ∫ _ : Ω, C ∂P := integral_mono_ae hiP (integrable_const _) (Filter.Eventually.of_forall hb)
      _ = C := by simp
  have hQ : (∫ ω, V ω ∂Q) ≤ C := by
    calc
      _ ≤ ∫ _ : Ω, C ∂Q := integral_mono_ae hiQ (integrable_const _) (Filter.Eventually.of_forall hb)
      _ = C := by simp [Q]
  have hc : (1 / 2 : ℝ) * C = R ^ 2 * correctorClock eta h / (4 * eta) := by
    dsimp [C]
    ring
  have he := correctorAuxiliaryTilt_entropy hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
  change klDiv Q P ≤ _ ∧ klDiv P Q ≤ _
  constructor
  · rw [he.1.2]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hQ (by norm_num)).trans_eq hc)
  · rw [he.2.2]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans_eq hc)

end SqrtDiffusion.Algorithm.Execution
