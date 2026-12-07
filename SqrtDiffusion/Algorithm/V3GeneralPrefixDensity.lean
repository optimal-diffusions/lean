import SqrtDiffusion.Algorithm.V3GeneralDensity

/-! # Signed-series density of the local transition for a general bounded drift

The prefix-conditional density of the tilt agrees almost everywhere with the signed
parametrix series of the shifted drift, on every interval whose smallness gate holds.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

omit heta hHc hR hDb in
private theorem measurable_prefixCutDrift (label : H × VectorPath 0 cut.val (Fin d)) :
    Measurable (Function.uncurry (cutForwardDrift eta D cut.val label.1)) :=
  (measurable_cutForwardDrift eta D hDm).comp
    (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)

/-- Literal signed transition at the genuine observed current state, retaining
all raw prefix information in the conditioning label. -/
def prefixSignedStateDensity (label : H × VectorPath 0 cut.val (Fin d))
    (t : Icc cut.val (Hc)) (ht : cut.val < t.val) : E → ℝ :=
  Simulation.driftSignedEndpointDensity d
    (cutForwardDrift eta D cut.val label.1)
    (h := eta*(t.val-cut.val)) (β := R/eta) (mul_pos heta (sub_pos.mpr ht)) (div_nonneg hR heta.le)
    (Measurable.comp
      (g := Function.uncurry (cutForwardDrift eta D cut.val label.1))
      (f := fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E => (q.1.val,q.2))
      (measurable_prefixCutDrift eta Hc D hDm cut label)
      (measurable_fst.subtype_val.prodMk measurable_snd))
    (fun u _ y => norm_cutForwardDrift_le eta R D heta hDb cut.val label.1 u y)
    (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩)

/-- A local smallness gate suffices at each queried endpoint. There is no
smallness restriction on the entire remaining corrector horizon. -/
theorem prefixStateDensity_eq_signed :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (Hc),
      ∀ ht : cut.val < t.val, (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 →
      ρ (label,t) =ᵐ[volume]
        prefixSignedStateDensity eta Hc R D heta hR hDm hDb cut label t ht := by
  filter_upwards [prefixStateDensity_forward_equation eta Hc R D heta hHc hR hDm hDb μ cut,
    prefixClockStateDensity_properties horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta heta
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label heq hρ
  intro t ht hsmall
  have htime (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      cut.val+u/eta ∈ Ioc cut.val (Hc) := by
    have hle : u/eta ≤ t.val-cut.val := (div_le_iff₀ heta).mpr (by nlinarith [hu.2])
    exact ⟨lt_add_of_pos_right _ (div_pos hu.1 heta),by linarith [t.property.2]⟩
  have hclock (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      u ∈ Ioc (0:ℝ) (eta*(Hc-cut.val)) :=
    ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) heta.le)⟩
  have hr : Measurable (Function.uncurry (r label)) :=
    Measurable.comp (g := fun q : ((H × VectorPath 0 cut.val (Fin d)) × ℝ) × E =>
      r q.1.1 q.1.2 q.2) (f := fun q : ℝ × E => ((label,q.1),q.2))
      (measurable_prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hEq (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      ∀ᵐ y ∂volume, r label u y = Simulation.heatDensity d u
        (y-Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
        Simulation.driftForwardOperator d
          (cutForwardDrift eta D cut.val label.1) (r label) u y := by
    have he := heq ⟨cut.val+u/eta, (htime u hu).1.le,(htime u hu).2⟩ (htime u hu).1
    have hc : eta*(cut.val+u/eta-cut.val) = u := by field_simp [heta.ne']; ring
    simpa only [hc] using he
  have H := Simulation.eq_driftSignedEndpointDensity_of_equation d
    (cutForwardDrift eta D cut.val label.1)
    (H := eta*(t.val-cut.val)) (β := R/eta) (div_nonneg hR heta.le)
    (measurable_prefixCutDrift eta Hc D hDm cut label)
    (fun u _ y => norm_cutForwardDrift_le eta R D heta hDb cut.val label.1 u y)
    hsmall (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) (r label) hr
    (fun u hu => (hρ u (hclock u hu)).1) (fun u hu => ?_) hEq
    (t := eta*(t.val-cut.val)) ⟨mul_pos heta (sub_pos.mpr ht),le_rfl⟩
  · have hrescale : r label (eta*(t.val-cut.val)) = ρ (label,t) := by
      funext x
      simp only [prefixClockStateDensity,mul_div_cancel_left₀ _ heta.ne',add_sub_cancel,
        projIcc_of_mem cut.property.2 t.property]
    rw [hrescale] at H
    exact H
  · simp_rw [abs_of_nonneg ((hρ u (hclock u hu)).2.2 _)]
    exact (hρ u (hclock u hu)).2.1.le

/-- The literal signed transition represents the actual prefix-conditional
endpoint probability, with positivity and normalization derived from that law. -/
theorem prefixSignedStateDensity_properties :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (Hc),
      ∀ ht : cut.val < t.val, (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 →
      Integrable (prefixSignedStateDensity eta Hc R D heta hR hDm hDb cut label t ht) volume ∧
      (∫ x, prefixSignedStateDensity eta Hc R D heta hR hDm hDb cut label t ht x) = 1 ∧
      (∀ᵐ x ∂volume, 0 ≤ prefixSignedStateDensity eta Hc R D heta hR hDm hDb cut label t ht x) ∧
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal
        (prefixSignedStateDensity eta Hc R D heta hR hDm hDb cut label t ht x)) =
        (κ label).map (fun p => Real.sqrt (2*eta) • p (prefixFutureTime cut t)) := by
  filter_upwards [prefixStateDensity_eq_signed eta Hc R D heta hHc hR hDm hDb μ cut,
    brownianPrefixGlobalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label he hρ
  intro t ht hsmall
  have ha := he t ht hsmall
  refine ⟨(hρ t ht).1.congr ha,(integral_congr_ae ha).symm.trans (hρ t ht).2.1,?_,?_⟩
  · filter_upwards [ha] with x hx
    rw [← hx]
    exact (hρ t ht).2.2.1 x
  calc
    _ = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (ρ (label,t) x)) := by
      apply withDensity_congr_ae
      filter_upwards [ha] with x hx
      exact congrArg ENNReal.ofReal hx.symm
    _ = _ := (hρ t ht).2.2.2
end SqrtDiffusion.Algorithm.V3General
