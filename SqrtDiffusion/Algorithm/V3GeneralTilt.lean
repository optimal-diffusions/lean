import SqrtDiffusion.Diffusion.BrownianCompensatedInitialLaw
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw

/-! # Girsanov tilt of a general bounded Borel drift

For an arbitrary bounded jointly measurable drift `D : H → ℝ → E → E` and an arbitrary
Brownian horizon `Hc ≥ 0`, the tilt `genTilt` is the law of
`(label, Brownian path)` after the Girsanov change of measure with the progressive
coefficient `(√(2 eta))⁻¹ D(label, t, √(2 eta) W_t)`.  Under it the compensated driver is a
Brownian motion independent of the label, and `√(2 eta) W` solves
`dX = D(label, t, X) dt + √(2 eta) dB` (the weak-solution facts below).
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (eta Hc R : ℝ) (D : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)

/-- Canonical scaled Brownian coordinate `√(2 eta) W_t`. -/
def genBaseline (t : Icc 0 Hc) (ω : H × VectorPath 0 Hc ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (2 * eta) • brownianValue t ω

/-- The drift sampled on the canonical scaled Brownian coordinate. -/
def baselineDrift (t : Icc 0 Hc) (ω : H × VectorPath 0 Hc ι) : EuclideanSpace ℝ ι :=
  D ω.1 t (genBaseline eta Hc t ω)

/-- Exact diffusion normalization of the drift. -/
def brownianCoefficient (t : Icc 0 Hc) (ω : H × VectorPath 0 Hc ι) : EuclideanSpace ℝ ι :=
  (Real.sqrt (2 * eta))⁻¹ • baselineDrift eta Hc D t ω

include hDm in
theorem isProgressive_brownianCoefficient :
    IsProgressive (brownianHistoryFiltration hHc) (brownianCoefficient eta Hc D) := by
  intro t
  let : MeasurableSpace (H × VectorPath 0 Hc ι) := brownianHistoryFiltration hHc t
  have hY : IsProgressive (brownianHistoryFiltration hHc) (genBaseline (H := H) (ι := ι) eta Hc) :=
    fun t => (isProgressive_brownianValue hHc t).const_smul (Real.sqrt (2 * eta))
  exact (hDm.comp ((((measurable_label_at hHc t id measurable_id).comp measurable_snd).prodMk
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))).prodMk
      (hY t))).const_smul ((Real.sqrt (2 * eta))⁻¹)

omit [MeasurableSpace H] in
include hDb in
theorem norm_brownianCoefficient_le (t : Icc 0 Hc) (ω : H × VectorPath 0 Hc ι) :
    ‖brownianCoefficient eta Hc D t ω‖ ≤ R / Real.sqrt (2 * eta) := by
  rw [brownianCoefficient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [div_eq_mul_inv, mul_comm, baselineDrift] using mul_le_mul_of_nonneg_left
    (hDb ω.1 t (genBaseline eta Hc t ω)) (inv_nonneg.mpr (Real.sqrt_nonneg (2 * eta)))


local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Y" => genBaseline (H := H) (ι := ι) eta Hc

/-- Terminal probability tilt built from the general bounded drift. -/
def genTilt (μ : Measure H) [IsProbabilityMeasure μ] : Measure (H × VectorPath 0 Hc ι) :=
  brownianEndpointTiltedMeasure hHc μ Θ hprog hK hbound 1

/-- Compensated driver, a Brownian motion independent of the label under the tilt. -/
def noisePath : H × VectorPath 0 Hc ι → VectorPath 0 Hc ι :=
  brownianCompensatedPath hHc Θ hprog hK hbound 1

local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb

theorem isProbabilityMeasure_genTilt (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Q μ) :=
  isProbabilityMeasure_brownianEndpointTiltedMeasure hHc μ Θ hprog hK hbound 1

/-- The tilt is equivalent to the Wiener reference `μ ⊗ vectorPathLaw`. -/
theorem genTilt_equivalent (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ ≪ μ.prod (vectorPathLaw hHc ι)) ∧ (μ.prod (vectorPathLaw hHc ι) ≪ Q μ) :=
  brownianEndpointTiltedMeasure_equivalent hHc μ Θ hprog hK hbound 1

/-- Full original-label independence of the compensated Brownian path. -/
theorem noisePath_joint_label_law (μ : Measure H) [IsProbabilityMeasure μ] :
    (Q μ).map (fun ω => (ω.1, noisePath eta Hc R D hHc hR hDm hDb ω)) =
      μ.prod (vectorPathLaw hHc ι) :=
  brownianCompensatedPath_joint_label_law hHc μ Θ hprog hK hbound 1

/-- Future compensated Brownian law relative to every event in the original raw history. -/
theorem noisePath_restricted_future_law (μ : Measure H) [IsProbabilityMeasure μ]
    (cut : Icc 0 Hc) (A : Set (H × VectorPath 0 Hc ι))
    (hA : MeasurableSet[brownianHistoryFiltration hHc cut] A) :
    ((Q μ).restrict A).map (fun ω => vectorFuture cut.property.1 cut.property.2
        (noisePath eta Hc R D hHc hR hDm hDb ω)) =
      Q μ A • vectorPathLaw cut.property.2 ι :=
  brownianCompensatedPath_restricted_future_law hHc μ Θ hprog hK hbound 1 cut A hA

/-- Adaptedness of the compensated path to the original raw history. -/
theorem stronglyAdapted_noisePath :
    StronglyAdapted (brownianHistoryFiltration hHc)
      (fun t ω => noisePath eta Hc R D hHc hR hDm hDb ω t) :=
  stronglyAdapted_brownianCompensatedPath hHc Θ hprog hK hbound 1

omit [MeasurableSpace H] in
include heta in
theorem baselineDrift_zeroExtension (u : ℝ) (ω : H × VectorPath 0 Hc ι) :
    intervalZero (baselineDrift eta Hc D) u ω =
      Real.sqrt (2 * eta) • intervalZero (brownianCoefficient eta Hc D) u ω := by
  have hs : Real.sqrt (2 * eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  by_cases hu : u ∈ Icc 0 Hc
  · rw [intervalZero_of_mem (baselineDrift eta Hc D) ⟨u, hu⟩ ω,
      intervalZero_of_mem (brownianCoefficient eta Hc D) ⟨u, hu⟩ ω]
    simp only [brownianCoefficient, smul_smul, mul_inv_cancel₀ hs, one_smul]
  · simp only [intervalZero_of_not_mem _ hu, smul_zero]

include hHc hR hDm hDb in
/-- Integrability of the drift along every raw path. -/
theorem integrable_baselineDrift (ω : H × VectorPath 0 Hc ι) :
    Integrable (fun u => intervalZero (baselineDrift eta Hc D) u ω) volume := by
  have hY : IsProgressive (brownianHistoryFiltration hHc) Y :=
    fun t => (isProgressive_brownianValue hHc t).const_smul (Real.sqrt (2 * eta))
  have hD : IsProgressive (brownianHistoryFiltration hHc) (baselineDrift eta Hc D) := by
    intro t
    let : MeasurableSpace (H × VectorPath 0 Hc ι) := brownianHistoryFiltration hHc t
    exact hDm.comp ((((measurable_label_at hHc t id measurable_id).comp measurable_snd).prodMk
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))).prodMk (hY t))
  exact integrable_intervalZero (baselineDrift eta Hc D) (measurable_process _ hHc _ hD) hR
    (fun t ω => hDb ω.1 t (Y t ω)) ω

include heta in
/-- Pathwise integral identity: under any tilt `√(2 eta) W` solves
`dX = D dt + √(2 eta) dB` with `B` the compensated driver. -/
theorem noisePath_equation (ω : H × VectorPath 0 Hc ι) (t : Icc 0 Hc) :
    Y t ω - Y ⟨0, le_rfl, hHc⟩ ω =
      Real.sqrt (2 * eta) • (noisePath eta Hc R D hHc hR hDm hDb ω t -
        noisePath eta Hc R D hHc hR hDm hDb ω ⟨0, le_rfl, hHc⟩) +
        ∫ u in Icc 0 t.val, intervalZero (baselineDrift eta Hc D) u ω := by
  have he : (∫ u in Icc 0 t.val, intervalZero (baselineDrift eta Hc D) u ω) =
      Real.sqrt (2 * eta) • ∫ u in Icc 0 t.val, intervalZero (brownianCoefficient eta Hc D) u ω := by
    simp only [baselineDrift_zeroExtension eta Hc D heta]
    exact integral_smul _ _
  have ht := brownianCompensatedPath_apply hHc Θ hprog hK hbound 1 ω t
  have h0 := brownianCompensatedPath_initial hHc Θ hprog hK hbound 1 ω
  change Y t ω - Y ⟨0, le_rfl, hHc⟩ ω =
    Real.sqrt (2 * eta) • (brownianCompensatedPath hHc Θ hprog hK hbound 1 ω t -
      brownianCompensatedPath hHc Θ hprog hK hbound 1 ω ⟨0, le_rfl, hHc⟩) + _
  rw [ht, h0, he]
  simp only [one_smul, genBaseline, brownianValue, smul_sub]
  abel

/-- Zero start under the tilt (a consequence of the tilted law, not a raw-path assumption). -/
theorem brownianBaseline_initial_ae (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂Q μ, Y ⟨0, le_rfl, hHc⟩ ω = 0 := by
  have hzero : ∀ᵐ ω ∂μ.prod (vectorPathLaw hHc ι), ω.2 ⟨0, le_rfl, hHc⟩ = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) hHc)
  have hac := (genTilt_equivalent eta Hc R D hHc hR hDm hDb μ).1
  filter_upwards [hac.ae_le hzero] with ω hω
  simp only [genBaseline, brownianValue, hω, smul_zero]

end SqrtDiffusion.Algorithm.V3General
