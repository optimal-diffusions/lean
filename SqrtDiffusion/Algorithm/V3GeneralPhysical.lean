import SqrtDiffusion.Algorithm.V3GeneralReduction
import SqrtDiffusion.Algorithm.V3GeneralTilt
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalEquation

/-!
# Physical weak solution of the damped bounded-drift SDE (`thm:bounded-drift`, damping `α > 0`)

Under the Girsanov tilt of the reduced drift (`V3GeneralReduction.reducedDrift`) the physical state
`X_τ = γ(τ) + e^{-ατ} √(2η) W_{σ(τ)}` solves, for every raw path, the integral equation
`X_t = γ(0) + ∫_0^t [γ' - α (X - γ) + f(u, X_u)] du + √(2η) B_t`, where
`B = dampedClockPathTransform (noisePath)` is a Brownian motion independent of the label.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Algorithm.Execution

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- The physical state of the reduced Brownian coordinate `√(2η) W`. -/
def physState {α η h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (γ : H → ℝ → E)
    (ω : H × VectorPath 0 (correctorClock α h) ι) (t : ℝ) : E :=
  γ ω.1 t + Real.exp (-α * t) • (Real.sqrt (2 * η) • ω.2 (physicalClockNode hα hh t))

/-- The physical drift `γ' - α (x - γ) + f`. -/
def physDrift (α : ℝ) (γ γ' : H → ℝ → E) (f : H → ℝ → E → E) (l : H) (u : ℝ) (x : E) : E :=
  γ' l u - α • (x - γ l u) + f l u x

section Pos
variable {α h β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hh : 0 ≤ h)
variable {γ : H → ℝ → EuclideanSpace ℝ ι} {f : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable (hγm : Measurable (fun p : H × ℝ => γ p.1 p.2))
variable (hfm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
variable (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β)
include hα hβ hh hγm hfm hfb

/-- The Girsanov tilt of the reduced drift, on the Brownian horizon `σ(h) = correctorClock α h`. -/
def redTilt (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    Measure (H × VectorPath 0 (correctorClock α h) ι) :=
  genTilt η (correctorClock α h) β (reducedDrift α h γ f) (correctorClock_nonneg hα hh) hβ
    (measurable_reducedDrift α h γ f hγm hfm) (norm_reducedDrift_le hα.le hβ γ f hfb) μ

/-- The compensated Brownian driver of the reduced tilt. -/
def redNoise (η : ℝ) : H × VectorPath 0 (correctorClock α h) ι → VectorPath 0 (correctorClock α h) ι :=
  noisePath η (correctorClock α h) β (reducedDrift α h γ f) (correctorClock_nonneg hα hh) hβ
    (measurable_reducedDrift α h γ f hγm hfm) (norm_reducedDrift_le hα.le hβ γ f hfb)

/-- The physical Brownian noise `B = ∫ e^{-αu} dW_{σ(u)}` of the tilt. -/
def physNoise (η : ℝ) (ω : H × VectorPath 0 (correctorClock α h) ι) : VectorPath 0 h ι :=
  dampedClockPathTransform hα hh (redNoise hα hβ hh hγm hfm hfb η ω)

theorem measurable_redNoise_pair (η : ℝ) :
    Measurable (fun ω : H × VectorPath 0 (correctorClock α h) ι =>
      (ω.1, redNoise hα hβ hh hγm hfm hfb η ω)) :=
  measurable_fst.prodMk (measurable_brownianCompensatedPath _ _ _ _ _ 1)

/-- Under the tilt, the physical noise is a Brownian motion independent of the label. -/
theorem physNoise_joint_label_law (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    (redTilt hα hβ hh hγm hfm hfb η μ).map (fun ω => (ω.1, physNoise hα hβ hh hγm hfm hfb η ω)) =
      μ.prod (vectorPathLaw hh ι) := by
  have h1 := noisePath_joint_label_law η (correctorClock α h) β (reducedDrift α h γ f)
    (correctorClock_nonneg hα hh) hβ (measurable_reducedDrift α h γ f hγm hfm)
    (norm_reducedDrift_le hα.le hβ γ f hfb) μ
  have hm : Measurable (fun p : H × VectorPath 0 (correctorClock α h) ι =>
      (p.1, dampedClockPathTransform hα hh p.2)) :=
    measurable_fst.prodMk ((measurable_dampedClockPathTransform hα hh).comp measurable_snd)
  have hW := measurable_redNoise_pair hα hβ hh hγm hfm hfb η
  have : (fun ω : H × VectorPath 0 (correctorClock α h) ι =>
      (ω.1, physNoise hα hβ hh hγm hfm hfb η ω)) =
      (fun p : H × VectorPath 0 (correctorClock α h) ι =>
        (p.1, dampedClockPathTransform hα hh p.2)) ∘
        (fun ω => (ω.1, redNoise hα hβ hh hγm hfm hfb η ω)) := rfl
  rw [this, ← Measure.map_map hm hW]
  change Measure.map _ (Measure.map _ (redTilt hα hβ hh hγm hfm hfb η μ)) = _
  have h1' : Measure.map (fun ω : H × VectorPath 0 (correctorClock α h) ι =>
      (ω.1, redNoise hα hβ hh hγm hfm hfb η ω)) (redTilt hα hβ hh hγm hfm hfb η μ) =
      μ.prod (vectorPathLaw (correctorClock_nonneg hα hh) ι) := h1
  rw [h1']
  have := Measure.map_prod_map μ (vectorPathLaw (correctorClock_nonneg hα hh) ι)
    (measurable_id (α := H)) (measurable_dampedClockPathTransform hα hh)
  rw [Measure.map_id, dampedClockPathTransform_law hα hh] at this
  rw [this]
  rfl

/-- Vector form of the physical noise `B_t = e^{-αt} W_{σ(t)} + α ∫_0^t e^{-αu} W_{σ(u)} du`. -/
theorem physNoise_vector_formula (η : ℝ) (ω : H × VectorPath 0 (correctorClock α h) ι)
    (t : Icc 0 h) :
    physNoise hα hβ hh hγm hfm hfb η ω t =
      Real.exp (-α * (t : ℝ)) • redNoise hα hβ hh hγm hfm hfb η ω (physicalClockNode hα hh t) +
      α • ∫ u in 0..(t : ℝ), Real.exp (-α * u) •
        redNoise hα hβ hh hγm hfm hfb η ω (physicalClockNode hα hh u) := by
  change dampedClockPathTransform hα hh (redNoise hα hβ hh hγm hfm hfb η ω) t = _
  rw [dampedClockPathTransform_vector_apply]
  simp only [dampedClockVector, projIcc_of_mem hh t.property]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.property.1] at hu
  simp only [projIcc_of_mem hh (show u ∈ Icc 0 h from ⟨hu.1, hu.2.trans t.property.2⟩)]

variable {γ' : H → ℝ → EuclideanSpace ℝ ι}

/-- **Physical integral equation** (every raw path): the physical state solves
`X_t = γ(0) + √(2η) B_t + ∫_0^t [γ' - α (X - γ) + f(u, X_u)] du`. -/
theorem physState_integralEquation (η : ℝ) (hη : 0 < η)
    (hγ' : ∀ l, LocallyIntegrable (γ' l) volume)
    (hγint : ∀ l t, γ l t = γ l 0 + ∫ u in 0..t, γ' l u)
    (ω : H × VectorPath 0 (correctorClock α h) ι) (t : Icc 0 h) :
    physState (η := η) hα hh γ ω t = γ ω.1 0 +
      Real.sqrt (2 * η) • physNoise hα hβ hh hγm hfm hfb η ω t +
      ∫ u in 0..(t : ℝ), physDrift α γ γ' f ω.1 u (physState (η := η) hα hh γ ω u) := by
  have hDm := measurable_reducedDrift α h γ f hγm hfm
  have hDb := norm_reducedDrift_le hα.le hβ γ f hfb
  have hHc := correctorClock_nonneg hα hh
  let Dr := reducedDrift α h γ f
  let W := redNoise hα hβ hh hγm hfm hfb η ω
  let y : ℝ → EuclideanSpace ℝ ι := fun u => Real.sqrt (2 * η) • ω.2 (physicalClockNode hα hh u)
  let w : ℝ → EuclideanSpace ℝ ι := fun u => W (physicalClockNode hα hh u)
  let g : ℝ → EuclideanSpace ℝ ι := fun u =>
    Real.exp (2 * α * u) • intervalZero (baselineDrift η (correctorClock α h) Dr) (correctorClock α u) ω
  let a : ℝ → ℝ := fun u => Real.exp (-α * u)
  have hn : Continuous (physicalClockNode (eta := α) (h := h) hα hh) :=
    ((continuous_correctorClock α).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  have hw : Continuous w := W.continuous.comp hn
  have hy : Continuous y := (ω.2.continuous.comp hn).const_smul (Real.sqrt (2 * η))
  have ha : Continuous a := by unfold a; fun_prop
  -- progressive measurability of the baseline drift
  have hYp : IsProgressive (brownianHistoryFiltration hHc)
      (genBaseline (H := H) (ι := ι) η (correctorClock α h)) :=
    fun t => (isProgressive_brownianValue hHc t).const_smul (Real.sqrt (2 * η))
  have hDp : IsProgressive (brownianHistoryFiltration hHc)
      (baselineDrift η (correctorClock α h) Dr) := by
    intro t
    let : MeasurableSpace (H × VectorPath 0 (correctorClock α h) ι) := brownianHistoryFiltration hHc t
    exact hDm.comp ((((measurable_label_at hHc t id measurable_id).comp measurable_snd).prodMk
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))).prodMk (hYp t))
  have hmeas : Measurable (fun v : ℝ => intervalZero (baselineDrift η (correctorClock α h) Dr) v ω) :=
    (measurable_intervalZero _ (measurable_process _ hHc _ hDp)).comp
      (measurable_id.prodMk measurable_const)
  have hbd : ∀ v : ℝ, ‖intervalZero (baselineDrift η (correctorClock α h) Dr) v ω‖ ≤ β := by
    intro v
    by_cases hv : v ∈ Icc 0 (correctorClock α h)
    · rw [intervalZero_of_mem _ ⟨v, hv⟩ ω]
      exact hDb _ _ _
    · rw [intervalZero_of_not_mem _ hv, norm_zero]; exact hβ
  have hg : LocallyIntegrable g volume :=
    locallyIntegrable_clockPulledDrift α β hβ _ hmeas hbd
  -- the raw initial value
  have h0 : genBaseline η (correctorClock α h) ⟨0, le_rfl, hHc⟩ ω =
      Real.sqrt (2 * η) • W ⟨0, le_rfl, hHc⟩ := by
    have hw0 := brownianCompensatedPath_initial hHc
      (brownianCoefficient η (correctorClock α h) Dr)
      (isProgressive_brownianCoefficient η (correctorClock α h) Dr hHc hDm)
      (div_nonneg hβ (Real.sqrt_nonneg (2 * η)))
      (norm_brownianCoefficient_le η (correctorClock α h) β Dr hDb) 1 ω
    change W ⟨0, le_rfl, hHc⟩ = ω.2 ⟨0, le_rfl, hHc⟩ at hw0
    simp only [genBaseline, brownianValue, hw0]
  have hrel : ∀ u ∈ Icc 0 h, y u = Real.sqrt (2 * η) • w u + 0 + ∫ v in 0..u, g v := by
    intro u hu
    have he := noisePath_equation η (correctorClock α h) β Dr hη hHc hβ hDm hDb ω
      (physicalClockNode hα hh u)
    have hi : (∫ v in Icc 0 (physicalClockNode hα hh u).val,
        intervalZero (baselineDrift η (correctorClock α h) Dr) v ω) = ∫ v in 0..u, g v := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (physicalClockNode hα hh u).property.1]
      change (∫ v in 0..correctorClock α (projIcc 0 h hh u),
        intervalZero (baselineDrift η (correctorClock α h) Dr) v ω) = _
      rw [projIcc_of_mem hh hu]
      exact (correctorClock_integral_substitution α hα u
        (fun v => intervalZero (baselineDrift η (correctorClock α h) Dr) v ω)).symm
    rw [h0, hi, smul_sub] at he
    rw [add_zero]
    calc y u = (genBaseline η (correctorClock α h) (physicalClockNode hα hh u) ω -
          Real.sqrt (2 * η) • W ⟨0, le_rfl, hHc⟩) + Real.sqrt (2 * η) • W ⟨0, le_rfl, hHc⟩ := by
          change _ = (y u - _) + _
          abel
      _ = _ := by
          rw [he]
          simp only [w, W, redNoise]
          abel
  have hv := damped_volterra_identity α (Real.sqrt (2 * η)) h hα y w hw 0 g hg hrel t
  have hb := physNoise_vector_formula hα hβ hh hγm hfm hfb η ω t
  change physNoise hα hβ hh hγm hfm hfb η ω t = a t • w t + α • ∫ u in 0..(t : ℝ), a u • w u at hb
  change a t • y t + α • (∫ u in 0..(t : ℝ), a u • y u) =
    Real.sqrt (2 * η) • (a t • w t + α • ∫ u in 0..(t : ℝ), a u • w u) + 0 +
      ∫ u in 0..(t : ℝ), a u • g u at hv
  rw [← hb, add_zero] at hv
  have hmem : ∀ u ∈ uIcc (0 : ℝ) t, u ∈ Icc 0 h := by
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact ⟨hu.1, hu.2.trans t.property.2⟩
  have hf1 : ∀ u ∈ Icc (0 : ℝ) h, a u • g u = f ω.1 u (physState (η := η) hα hh γ ω u) := by
    intro u hu
    have hmemσ : correctorClock α u ∈ Icc 0 (correctorClock α h) :=
      ⟨correctorClock_nonneg hα hu.1, (correctorClock_strictMono hα).monotone hu.2⟩
    have hrd := reducedDrift_clock (α := α) (h := h) hα.le hu γ f ω.1 (y u)
    simp only [g, a, intervalZero_of_mem _ ⟨_, hmemσ⟩ ω, baselineDrift, genBaseline]
    have hnode : (⟨correctorClock α u, hmemσ⟩ : Icc 0 (correctorClock α h)) =
        physicalClockNode hα hh u :=
      Subtype.ext (by simp [physicalClockNode, projIcc_of_mem hh hu])
    have hy' : Real.sqrt (2 * η) • brownianValue (⟨correctorClock α u, hmemσ⟩ :
        Icc 0 (correctorClock α h)) ω = y u := by rw [hnode]; rfl
    rw [hy']
    have hD : Dr ω.1 (correctorClock α u) (y u) =
        reducedDrift α h γ f ω.1 (bdClock α u) (y u) := by rw [bdClock_pos_damping hα]
    rw [hD, hrd, smul_smul, smul_smul]
    have : Real.exp (-α * u) * Real.exp (2 * α * u) * Real.exp (-α * u) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : -α * u + 2 * α * u + -α * u = 0 := by ring
      rw [this, Real.exp_zero]
    rw [this, one_smul]
    rfl
  have hX : ∀ u : ℝ, physState (η := η) hα hh γ ω u - γ ω.1 u = a u • y u := by
    intro u; change γ ω.1 u + a u • y u - γ ω.1 u = _; abel
  have hγi : IntervalIntegrable (γ' ω.1) volume 0 t :=
    (intervalIntegrable_iff').mpr ((hγ' ω.1).integrableOn_isCompact isCompact_uIcc)
  have hayi : IntervalIntegrable (fun u => a u • y u) volume 0 t :=
    (ha.smul hy).intervalIntegrable 0 t
  have hagi : IntervalIntegrable (fun u => a u • g u) volume 0 t :=
    ((intervalIntegrable_iff').mpr (hg.integrableOn_isCompact isCompact_uIcc)).continuousOn_smul
      ha.continuousOn
  have hint : (∫ u in 0..(t : ℝ), physDrift α γ γ' f ω.1 u (physState (η := η) hα hh γ ω u)) =
      (∫ u in 0..(t : ℝ), γ' ω.1 u) - α • (∫ u in 0..(t : ℝ), a u • y u) +
        ∫ u in 0..(t : ℝ), a u • g u := by
    have e1 : (∫ u in 0..(t : ℝ), α • (a u • y u)) = α • ∫ u in 0..(t : ℝ), a u • y u :=
      intervalIntegral.integral_smul _ _
    have hayi' : IntervalIntegrable (fun u => α • (a u • y u)) volume 0 t := hayi.smul α
    rw [← e1, ← intervalIntegral.integral_sub hγi hayi',
      ← intervalIntegral.integral_add (hγi.sub hayi') hagi]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := hmem u hu
    dsimp only
    rw [hf1 u hu', physDrift, hX u]
  rw [hint]
  change γ ω.1 t + a t • y t = _
  rw [hγint ω.1 t]
  have hv' : a t • y t = Real.sqrt (2 * η) • physNoise hα hβ hh hγm hfm hfb η ω t +
      (∫ u in 0..(t : ℝ), a u • g u) - α • (∫ u in 0..(t : ℝ), a u • y u) := by
    rw [eq_sub_iff_add_eq]; exact hv
  rw [hv']
  abel

/-- The tilt supplies the initial state: `X_0 = γ(0)` almost surely. -/
theorem physState_initial_ae (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(redTilt hα hβ hh hγm hfm hfb η μ),
      physState (η := η) hα hh γ ω 0 = γ ω.1 0 := by
  filter_upwards [brownianBaseline_initial_ae η (correctorClock α h) β (reducedDrift α h γ f)
    (correctorClock_nonneg hα hh) hβ (measurable_reducedDrift α h γ f hγm hfm)
    (norm_reducedDrift_le hα.le hβ γ f hfb) μ] with ω hω
  have hn : physicalClockNode hα hh (0 : ℝ) = ⟨0, le_rfl, correctorClock_nonneg hα hh⟩ := by
    apply Subtype.ext
    simp [physicalClockNode]
  have : Real.sqrt (2 * η) • ω.2 ⟨0, le_rfl, correctorClock_nonneg hα hh⟩ = 0 := hω
  simp only [physState, hn, this, smul_zero, add_zero]

end Pos

section Zero
variable {h β : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
variable {γ γ' : H → ℝ → EuclideanSpace ℝ ι} {f : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable (hγm : Measurable (fun p : H × ℝ => γ p.1 p.2))
variable (hfm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
variable (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β)
include hβ hh hγm hfm hfb

/-- Zero damping: the tilt of the reduced drift on the Brownian horizon `h`. -/
def redTilt0 (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] : Measure (H × VectorPath 0 h ι) :=
  genTilt η h β (reducedDrift 0 h γ f) hh hβ (measurable_reducedDrift 0 h γ f hγm hfm)
    (norm_reducedDrift_le le_rfl hβ γ f hfb) μ

/-- Zero damping: the Brownian driver of the tilt. -/
def redNoise0 (η : ℝ) : H × VectorPath 0 h ι → VectorPath 0 h ι :=
  noisePath η h β (reducedDrift 0 h γ f) hh hβ (measurable_reducedDrift 0 h γ f hγm hfm)
    (norm_reducedDrift_le le_rfl hβ γ f hfb)

/-- Zero damping: the physical state `X_u = γ(u) + √(2η) W_u`. -/
def physState0 (η : ℝ) (ω : H × VectorPath 0 h ι) (u : ℝ) : EuclideanSpace ℝ ι :=
  γ ω.1 u + Real.sqrt (2 * η) • ω.2 (projIcc 0 h hh u)

/-- **Physical integral equation, `α = 0`** (every raw path):
`X_t = γ(0) + √(2η) B_t + ∫_0^t [γ' + f(u, X_u)] du`, `B` the driver of the tilt. -/
theorem physState0_integralEquation (η : ℝ) (hη : 0 < η)
    (hγ' : ∀ l, LocallyIntegrable (γ' l) volume)
    (hγint : ∀ l t, γ l t = γ l 0 + ∫ u in 0..t, γ' l u)
    (ω : H × VectorPath 0 h ι) (t : Icc 0 h) :
    physState0 (γ := γ) hh η ω t = γ ω.1 0 +
      Real.sqrt (2 * η) • redNoise0 hβ hh hγm hfm hfb η ω t +
      ∫ u in 0..(t : ℝ), physDrift 0 γ γ' f ω.1 u (physState0 (γ := γ) hh η ω u) := by
  have hDm := measurable_reducedDrift 0 h γ f hγm hfm
  have hDb := norm_reducedDrift_le (le_refl (0:ℝ)) hβ γ f hfb
  let Dr := reducedDrift 0 h γ f
  have he := noisePath_equation η h β Dr hη hh hβ hDm hDb ω t
  have h0 : genBaseline η h ⟨0, le_rfl, hh⟩ ω =
      Real.sqrt (2 * η) • redNoise0 hβ hh hγm hfm hfb η ω ⟨0, le_rfl, hh⟩ := by
    have hw0 := brownianCompensatedPath_initial hh
      (brownianCoefficient η h Dr)
      (isProgressive_brownianCoefficient η h Dr hh hDm)
      (div_nonneg hβ (Real.sqrt_nonneg (2 * η)))
      (norm_brownianCoefficient_le η h β Dr hDb) 1 ω
    change redNoise0 hβ hh hγm hfm hfb η ω ⟨0, le_rfl, hh⟩ = ω.2 ⟨0, le_rfl, hh⟩ at hw0
    simp only [genBaseline, brownianValue, hw0]
  have hint := integrable_baselineDrift η h β Dr hh hβ hDm hDb ω
  have hpt : ∀ u ∈ Icc (0 : ℝ) h, intervalZero (baselineDrift η h Dr) u ω =
      f ω.1 u (physState0 (γ := γ) hh η ω u) := by
    intro u hu
    rw [intervalZero_of_mem _ ⟨u, hu⟩ ω]
    simp only [baselineDrift, genBaseline, brownianValue, Dr, reducedDrift, bdClock_zero_damping,
      bdInv_zero_damping, hu, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero, one_smul, physState0,
      projIcc_of_mem hh hu]
  have hmem : ∀ u ∈ uIcc (0 : ℝ) t, u ∈ Icc 0 h := by
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact ⟨hu.1, hu.2.trans t.property.2⟩
  have hγi : IntervalIntegrable (γ' ω.1) volume 0 t :=
    (intervalIntegrable_iff').mpr ((hγ' ω.1).integrableOn_isCompact isCompact_uIcc)
  have hfi : IntervalIntegrable (fun u => f ω.1 u (physState0 (γ := γ) hh η ω u)) volume 0 t := by
    have : IntervalIntegrable (fun u => intervalZero (baselineDrift η h Dr) u ω) volume 0 t :=
      hint.intervalIntegrable
    refine this.congr_uIoo ?_
    intro u hu
    rw [uIoo_of_le t.property.1] at hu
    exact hpt u ⟨hu.1.le, hu.2.le.trans t.property.2⟩
  have hI : (∫ u in Icc 0 (t : ℝ), intervalZero (baselineDrift η h Dr) u ω) =
      ∫ u in 0..(t : ℝ), f ω.1 u (physState0 (γ := γ) hh η ω u) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.property.1]
    apply intervalIntegral.integral_congr
    intro u hu
    exact hpt u (hmem u hu)
  rw [h0, hI, smul_sub] at he
  have hd : (∫ u in 0..(t : ℝ), physDrift 0 γ γ' f ω.1 u (physState0 (γ := γ) hh η ω u)) =
      (∫ u in 0..(t : ℝ), γ' ω.1 u) + ∫ u in 0..(t : ℝ), f ω.1 u (physState0 (γ := γ) hh η ω u) := by
    rw [← intervalIntegral.integral_add hγi hfi]
    apply intervalIntegral.integral_congr
    intro u _
    simp [physDrift]
  rw [hd]
  have hX : physState0 (γ := γ) hh η ω t = γ ω.1 t + genBaseline η h t ω := by
    simp [physState0, genBaseline, brownianValue, projIcc_of_mem hh t.property]
  rw [hX, hγint ω.1 t]
  have : genBaseline η h t ω = Real.sqrt (2 * η) • redNoise0 hβ hh hγm hfm hfb η ω t +
      ∫ u in 0..(t : ℝ), f ω.1 u (physState0 (γ := γ) hh η ω u) := by
    have h2 := eq_add_of_sub_eq he
    rw [h2]
    simp only [redNoise0]
    abel
  rw [this]
  abel

/-- Zero damping: the driver of the tilt is a Brownian motion independent of the label. -/
theorem redNoise0_joint_label_law (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    (redTilt0 hβ hh hγm hfm hfb η μ).map (fun ω => (ω.1, redNoise0 hβ hh hγm hfm hfb η ω)) =
      μ.prod (vectorPathLaw hh ι) :=
  noisePath_joint_label_law η h β (reducedDrift 0 h γ f) hh hβ
    (measurable_reducedDrift 0 h γ f hγm hfm) (norm_reducedDrift_le le_rfl hβ γ f hfb) μ

/-- The tilt supplies the initial state: `X_0 = γ(0)` almost surely. -/
theorem physState0_initial_ae (η : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(redTilt0 hβ hh hγm hfm hfb η μ), physState0 (γ := γ) hh η ω 0 = γ ω.1 0 := by
  filter_upwards [brownianBaseline_initial_ae η h β (reducedDrift 0 h γ f) hh hβ
    (measurable_reducedDrift 0 h γ f hγm hfm) (norm_reducedDrift_le le_rfl hβ γ f hfb) μ] with ω hω
  have : Real.sqrt (2 * η) • ω.2 ⟨0, le_rfl, hh⟩ = 0 := hω
  simp only [physState0, projIcc_of_mem hh (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh⟩)]
  simpa using this

end Zero

end SqrtDiffusion.Algorithm.V3General
