import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedDrift
import SqrtDiffusion.Algorithm.Execution.CorrectorDriftProgressive
import SqrtDiffusion.Diffusion.BrownianCompensatedInitialLaw
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw

/-! # Actual labelled path tilt of the literal v3 retarded program

The bounded normalized coefficient comes from running the new program on the
canonical Brownian baseline. The original label and raw history are retained.
The old unlagged auxiliary tilt is a different definition and remains unchanged.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Literal v3 program result with its off-domain zero branch and full label. -/
def labelledDrift {a b : ℝ} (sigma : ℝ) (ω : H × VectorPath a b ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (run score (driftProgram hJ s h eta R (z ω.1) (m ω.1) (stored ω.1) sigma x)).1

omit [MeasurableSpace H] in
theorem norm_labelledDrift_le (heta : 0 < eta) (hR : 0 ≤ R)
    {a b : ℝ} (sigma : ℝ) (ω : H × VectorPath a b ι) (x : EuclideanSpace ℝ ι) :
    ‖labelledDrift hJ s h eta R z m stored score sigma ω x‖ ≤ R :=
  norm_run_driftProgram_le hJ s h eta R heta hR score (z ω.1) (m ω.1) (stored ω.1) sigma x

theorem isProgressive_labelledDrift {a b : ℝ} (hab : a ≤ b)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score))
    (X : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hX : IsProgressive (brownianHistoryFiltration hab) X) :
    IsProgressive (brownianHistoryFiltration hab)
      (fun t ω => labelledDrift hJ s h eta R z m stored score t ω (X t ω)) := by
  intro t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  exact measurable_driftProgram_result hJ s h eta R
    ((measurable_label_at hab t z hz).comp measurable_snd)
    ((measurable_label_at hab t m hm).comp measurable_snd) (hX t)
    ((measurable_label_at hab t stored hp).comp measurable_snd)
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)) score hscore

local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta

/-- Actual bounded v3 drift sampled on the canonical scaled Brownian coordinate. -/
def baselineDrift (t : Icc 0 (correctorClock eta h)) (ω : Ω) : EuclideanSpace ℝ ι :=
  labelledDrift hJ s h eta R z m stored score t ω (Y t ω)

/-- Exact diffusion normalization; no terminal Ito convergence is assumed. -/
def brownianCoefficient (t : Icc 0 (correctorClock eta h)) (ω : Ω) : EuclideanSpace ℝ ι :=
  (Real.sqrt (2 * eta))⁻¹ • baselineDrift hJ s h eta R z m stored score t ω

variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "D" => baselineDrift hJ s h eta R z m stored score

include hz hm hp hscore in
theorem isProgressive_brownianCoefficient :
    IsProgressive (brownianHistoryFiltration horizon) Θ := by
  have hY : IsProgressive (brownianHistoryFiltration horizon) Y :=
    fun t => (isProgressive_brownianValue horizon t).const_smul (Real.sqrt (2 * eta))
  have hD := isProgressive_labelledDrift hJ s h eta R z m stored score
    horizon hz hm hp hscore Y hY
  exact fun t => (hD t).const_smul ((Real.sqrt (2 * eta))⁻¹)

include heta hR in
omit [MeasurableSpace H] in
theorem norm_brownianCoefficient_le (t : Icc 0 (correctorClock eta h)) (ω : Ω) :
    ‖Θ t ω‖ ≤ R / Real.sqrt (2 * eta) := by
  rw [brownianCoefficient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [div_eq_mul_inv, mul_comm, baselineDrift] using mul_le_mul_of_nonneg_left
    (norm_labelledDrift_le hJ s h eta R z m stored score heta hR t ω (Y t ω))
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * eta)))

local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR

/-- Terminal probability tilt built from this actual v3 program coefficient. -/
def auxiliaryTilt (μ : Measure H) [IsProbabilityMeasure μ] : Measure Ω :=
  brownianEndpointTiltedMeasure horizon μ Θ hprog hK hbound 1

/-- Literal continuous compensated driver under the actual v3 tilt. -/
def noisePath : Ω → VectorPath 0 (correctorClock eta h) ι :=
  brownianCompensatedPath horizon Θ hprog hK hbound 1

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "W" => noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore

theorem isProbabilityMeasure_auxiliaryTilt (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Q μ) :=
  isProbabilityMeasure_brownianEndpointTiltedMeasure horizon μ Θ hprog hK hbound 1

theorem auxiliaryTilt_equivalent (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ ≪ μ.prod (vectorPathLaw horizon ι)) ∧ (μ.prod (vectorPathLaw horizon ι) ≪ Q μ) :=
  brownianEndpointTiltedMeasure_equivalent horizon μ Θ hprog hK hbound 1

/-- Full original-label independence of the compensated Brownian path. -/
theorem noisePath_joint_label_law (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ).map (fun ω => (ω.1, W ω)) = μ.prod (vectorPathLaw horizon ι) :=
  brownianCompensatedPath_joint_label_law horizon μ Θ hprog hK hbound 1

/-- Future Brownian law relative to every event in the original raw history. -/
theorem noisePath_restricted_future_law (μ : Measure H) [IsProbabilityMeasure μ]
    (cut : Icc 0 (correctorClock eta h)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration horizon cut] A) :
    ((Q μ).restrict A).map (fun ω => vectorFuture cut.property.1 cut.property.2 (W ω)) =
      Q μ A • vectorPathLaw cut.property.2 ι :=
  brownianCompensatedPath_restricted_future_law horizon μ Θ hprog hK hbound 1 cut A hA

/-- Original-raw-history adaptedness of the actual compensated path. -/
theorem stronglyAdapted_noisePath :
    StronglyAdapted (brownianHistoryFiltration horizon) (fun t ω => W ω t) :=
  stronglyAdapted_brownianCompensatedPath horizon Θ hprog hK hbound 1

include heta in
omit [MeasurableSpace H] in
theorem baselineDrift_zeroExtension (u : ℝ) (ω : Ω) :
    intervalZero D u ω = Real.sqrt (2 * eta) • intervalZero Θ u ω := by
  have hs : Real.sqrt (2 * eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  by_cases hu : u ∈ Icc 0 (correctorClock eta h)
  · rw [intervalZero_of_mem D ⟨u, hu⟩ ω, intervalZero_of_mem Θ ⟨u, hu⟩ ω]
    simp only [brownianCoefficient, smul_smul, mul_inv_cancel₀ hs, one_smul]
  · simp only [intervalZero_of_not_mem _ hu, smul_zero]

include heta hh hR hz hm hp hscore in
/-- Genuine integrability of the literal new program drift on every raw path. -/
theorem integrable_baselineDrift (ω : Ω) :
    Integrable (fun u => intervalZero D u ω) volume := by
  have hY : IsProgressive (brownianHistoryFiltration horizon) Y :=
    fun t => (isProgressive_brownianValue horizon t).const_smul (Real.sqrt (2 * eta))
  have hD := isProgressive_labelledDrift hJ s h eta R z m stored score
    horizon hz hm hp hscore Y hY
  exact integrable_intervalZero D (measurable_process _ horizon D hD) hR
    (fun t ω => norm_labelledDrift_le hJ s h eta R z m stored score heta hR t ω (Y t ω)) ω

/-- Pathwise integral identity for the actual new drift, retaining raw initial coordinate. -/
theorem noisePath_equation (ω : Ω) (t : Icc 0 (correctorClock eta h)) :
    Y t ω - Y ⟨0, le_rfl, horizon⟩ ω =
      Real.sqrt (2 * eta) • (W ω t - W ω ⟨0, le_rfl, horizon⟩) +
        ∫ u in Icc 0 t.val, intervalZero D u ω := by
  have he : (∫ u in Icc 0 t.val, intervalZero D u ω) =
      Real.sqrt (2 * eta) • ∫ u in Icc 0 t.val, intervalZero Θ u ω := by
    simp only [baselineDrift_zeroExtension hJ s h eta R z m stored score heta]
    exact integral_smul _ _
  have ht := brownianCompensatedPath_apply horizon Θ hprog hK hbound 1 ω t
  have h0 := brownianCompensatedPath_initial horizon Θ hprog hK hbound 1 ω
  change Y t ω - Y ⟨0, le_rfl, horizon⟩ ω =
    Real.sqrt (2 * eta) • (brownianCompensatedPath horizon Θ hprog hK hbound 1 ω t -
      brownianCompensatedPath horizon Θ hprog hK hbound 1 ω ⟨0, le_rfl, horizon⟩) + _
  rw [ht, h0, he]
  simp only [one_smul, correctorBrownianBaseline, brownianValue, smul_sub]
  abel

/-- Zero start is a consequence of the actual tilted law, not a raw-path assumption. -/
theorem brownianBaseline_initial_ae (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂Q μ, Y ⟨0, le_rfl, horizon⟩ ω = 0 := by
  have hzero : ∀ᵐ ω ∂μ.prod (vectorPathLaw horizon ι), ω.2 ⟨0, le_rfl, horizon⟩ = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) horizon)
  have hac := (auxiliaryTilt_equivalent hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ).1
  filter_upwards [hac.ae_le hzero] with ω hω
  simp only [correctorBrownianBaseline, brownianValue, hω, smul_zero]

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
