import SqrtDiffusion.Simulation.PhysicalTimeForwardTransport

/-!
# The existing physical target's literal forward equation

This is an adapter of `V3General.prefixStateDensity_forward_equation`.
The retained label contains the entire raw prefix. No smallness gate, new
Girsanov construction, or target-equals-series premise is introduced.

Joint measurable global inputs are the existing construction's interface.
For manuscript-only interval Borel data and an AC guide, the zero extension
and AC derivative-integral extension remain explicit source-adapter obligations.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {H : Type*} [MeasurableSpace H]

/-- A physical cut represented in the old Brownian clock. -/
def physicalPrefixCut {alpha h : ℝ} (halpha : 0 ≤ alpha) (s : Icc 0 h) :
    Icc 0 (bdClock alpha h) :=
  ⟨bdClock alpha s,bdClock_nonneg halpha s.property.1,monotone_bdClock halpha s.property.2⟩

variable (eta alpha h beta : ℝ)
variable (gamma : H → ℝ → (EuclideanSpace ℝ (Fin d))) (f : H → ℝ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)))
variable (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
variable (hgamma : Measurable (fun p : H × ℝ => gamma p.1 p.2))
variable (hfm : Measurable (fun p : (H × ℝ) × (EuclideanSpace ℝ (Fin d)) => f p.1.1 p.1.2 p.2))
variable (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
variable (mu : Measure H) [IsProbabilityMeasure mu]
variable (s : Icc 0 h)
local notation "Hc" => bdClock alpha h
local notation "hHc" => bdClock_nonneg halpha hh
local notation "D" => reducedDrift alpha h gamma f
local notation "hDm" => measurable_reducedDrift alpha h gamma f hgamma hfm
local notation "hDb" => norm_reducedDrift_le halpha hbeta gamma f hfb
local notation "Theta" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hbeta (Real.sqrt_nonneg (2*eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc beta D hDb
local notation "Q" => genTilt eta Hc beta D hHc hbeta hDm hDb mu
attribute [local instance] isProbabilityMeasure_genTilt
local notation "cut" => physicalPrefixCut halpha s
local notation "r" => prefixClockStateDensity hHc mu Theta hprog hK hbound 1
  (Real.sqrt (2*eta)) cut eta
local notation "rho" => brownianPrefixGlobalStateDensityReal hHc mu Theta hprog hK hbound 1
  (Real.sqrt (2*eta)) cut

include heta halpha hh hbeta hgamma hfm hfb

/-- The actual conditional state density after the physical affine pushforward
satisfies the literal reference-kernel equation at every future physical time.
The starting point is the observed physical prefix state, not zero. -/
theorem prefixStateDensity_physical_forward_equation :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc (s : ℝ) h, (s : ℝ) < t.val →
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        transportDensity d eta alpha (gamma label.1) s (r label) t y =
          referenceDensity d eta alpha (gamma label.1) s t
            (fromReduced d alpha (gamma label.1) s
              (Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩)) y +
          physicalForwardOperator d eta alpha (gamma label.1) (f label.1)
            (transportDensity d eta alpha (gamma label.1) s (r label)) s t y := by
  filter_upwards [prefixStateDensity_forward_equation eta Hc beta D heta hHc hbeta hDm hDb mu cut,
    prefixForwardStateDensity_triple eta Hc beta D heta hHc hbeta hDm hDb mu cut]
    with label heq htriple
  intro t ht
  let tc : Icc (cut).val Hc := ⟨bdClock alpha t,
    monotone_bdClock halpha t.property.1,monotone_bdClock halpha t.property.2⟩
  have htc : (cut).val < tc.val := strictMono_bdClock halpha ht
  have hT : elapsedClock eta alpha s t ∈ Ioc 0 (eta*(Hc-(cut).val)) :=
    ⟨elapsedClock_pos heta halpha ht,
      mul_le_mul_of_nonneg_left (sub_le_sub_right (monotone_bdClock halpha t.property.2) _) heta.le⟩
  have hEq := (toReduced_quasiMeasurePreserving d alpha (gamma label.1) t).ae (heq tc htc)
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hi := hassoc.integrable_comp_of_integrable (htriple _ hT).1
  have hsections := (toReduced_quasiMeasurePreserving d alpha (gamma label.1) t).ae hi.prod_left_ae
  filter_upwards [hEq,hsections] with y hy hiy
  change r label (elapsedClock eta alpha s t) (toReduced d alpha (gamma label.1) t y) = _ at hy
  change Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d)) => r label q.1 q.2 *
    driftForwardKernel d (cutForwardDrift eta D (cut).val label.1)
      (elapsedClock eta alpha s t) q.1 q.2 (toReduced d alpha (gamma label.1) t y))
    (volume.prod volume) at hiy
  rw [transportDensity,hy,mul_add]
  apply congrArg₂ (· + ·)
  · rw [referenceDensity_eq_transported_heat d heta halpha ht,toReduced_fromReduced]
    rfl
  · exact driftForwardOperator_transport gamma f heta halpha s.property.1 ht t.property.2 label.1
      (r label) y hiy

/-- Positivity, integrability and probability mass are inherited from the old
conditional density under the exact physical Jacobian. -/
theorem prefixStateDensity_physical_properties :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc (s : ℝ) h, (s : ℝ) < t.val →
      Integrable (transportDensity d eta alpha (gamma label.1) s (r label) t) volume ∧
      (∫ y, transportDensity d eta alpha (gamma label.1) s (r label) t y) = 1 ∧
      (∀ y, 0 ≤ transportDensity d eta alpha (gamma label.1) s (r label) t y) := by
  filter_upwards [prefixClockStateDensity_properties hHc mu Theta hprog hK hbound 1
    (Real.sqrt (2*eta)) cut eta heta (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label hp
  intro t ht
  have hT : elapsedClock eta alpha s t ∈ Ioc 0 (eta*(Hc-(cut).val)) :=
    ⟨elapsedClock_pos heta halpha ht,
      mul_le_mul_of_nonneg_left (sub_le_sub_right (monotone_bdClock halpha t.property.2) _) heta.le⟩
  obtain ⟨hi,hm,hn⟩ := hp _ hT
  refine ⟨integrable_toReduced d alpha (gamma label.1) t hi,?_,?_⟩
  · exact (integral_toReduced d alpha (gamma label.1) t _).trans hm
  · intro y
    exact mul_nonneg (physicalJacobian_pos d alpha t).le (hn _)

/-- The transported density represents the affine pushforward of the existing
prefix-conditional endpoint law under the same reduced Girsanov tilt. -/
theorem prefixStateDensity_physical_endpoint_law :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc (s : ℝ) h, (s : ℝ) < t.val →
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity (fun y => ENNReal.ofReal
        (transportDensity d eta alpha (gamma label.1) s (r label) t y)) =
      (condDistrib (Prod.snd : H × VectorPath 0 Hc (Fin d) → VectorPath 0 Hc (Fin d))
        (prefixObservation cut) Q label).map
        (fun path => fromReduced d alpha (gamma label.1) t
          (Real.sqrt (2*eta) • path
            ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
              monotone_bdClock halpha t.property.2⟩)) := by
  filter_upwards [brownianPrefixGlobalStateDensityReal_properties hHc mu Theta hprog hK hbound 1
    (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label hp
  intro t ht
  let tc : Icc (cut).val Hc := ⟨bdClock alpha t,
    monotone_bdClock halpha t.property.1,monotone_bdClock halpha t.property.2⟩
  have htc : (cut).val < tc.val := strictMono_bdClock halpha ht
  have hrho : r label (elapsedClock eta alpha s t) = rho (label,tc) := by
    funext x
    change r label (eta * (tc.val - (cut).val)) x = rho (label,tc) x
    simp only [prefixClockStateDensity,mul_div_cancel_left₀ _ heta.ne',
      add_sub_cancel,projIcc_of_mem (cut).property.2 tc.property]
  have hm : Measurable (r label (elapsedClock eta alpha s t)) :=
    Measurable.comp (g := fun q : ((H × VectorPath 0 (cut).val (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) =>
      r q.1.1 q.1.2 q.2)
      (f := fun y : EuclideanSpace ℝ (Fin d) => ((label,elapsedClock eta alpha s t),y))
      (measurable_prefixClockStateDensity hHc mu Theta hprog hK hbound 1
        (Real.sqrt (2*eta)) cut eta)
      ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have he := map_withDensity_fromReduced d alpha (gamma label.1) t
    (r label (elapsedClock eta alpha s t)) hm
  change _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity (fun y => ENNReal.ofReal
    (transportDensity d eta alpha (gamma label.1) s (r label) t y)) at he
  rw [← he,hrho,(hp tc htc).2.2.2]
  exact Measure.map_map (by unfold fromReduced; fun_prop)
    (show Measurable (fun p : VectorPath 0 Hc (Fin d) =>
      Real.sqrt (2*eta) • p (prefixFutureTime cut tc)) from
        (ContinuousMap.measurable_eval (prefixFutureTime cut tc)).const_smul (Real.sqrt (2*eta)))

omit heta in
/-- The inherited family is jointly measurable in physical time and position;
fixed-time conditional projections alone would not provide this fact. -/
theorem measurable_prefixStateDensity_physical
    (label : H × VectorPath 0 (bdClock alpha s) (Fin d)) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d)) =>
      transportDensity d eta alpha (gamma label.1) s (r label) q.1 q.2) := by
  have hg : Measurable (gamma label.1) := hgamma.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d)) => r label q.1 q.2) :=
    Measurable.comp (g := fun q : ((H × VectorPath 0 (cut).val (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) =>
      r q.1.1 q.1.2 q.2) (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) => ((label,q.1),q.2))
      (measurable_prefixClockStateDensity hHc mu Theta hprog hK hbound 1
        (Real.sqrt (2*eta)) cut eta)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have ha : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d)) => toReduced d alpha (gamma label.1) q.1 q.2) := by
    unfold toReduced
    exact (measurable_fst.const_mul alpha).exp.smul (measurable_snd.sub (hg.comp measurable_fst))
  exact ((measurable_fst.const_mul alpha).exp.pow_const d).mul
    (Measurable.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin d) => r label q.1 q.2)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        (elapsedClock eta alpha s q.1,toReduced d alpha (gamma label.1) q.1 q.2)) hm
      (((continuous_elapsedClock eta alpha s).measurable.comp measurable_fst).prodMk ha))

/-- Full physical time/source/terminal integrability for the actual target
family. This is stronger than a.e. fixed-endpoint section integrability. -/
theorem prefixStateDensity_physical_forward_triple :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc (s : ℝ) h, (s : ℝ) < t.val →
      Integrable (fun q : ℝ × ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) =>
        transportDensity d eta alpha (gamma label.1) s (r label) q.1 q.2.1 *
          physicalForwardKernel d eta alpha (gamma label.1) (f label.1) s t q.1 q.2.1 q.2.2)
        (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × ((EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))),
        |transportDensity d eta alpha (gamma label.1) s (r label) q.1 q.2.1 *
          physicalForwardKernel d eta alpha (gamma label.1) (f label.1) s t q.1 q.2.1 q.2.2|
        ∂(volume.prod (volume.prod volume))) ≤ beta*Real.sqrt (2*(t-s)/eta) := by
  filter_upwards [prefixStateDensity_physical_properties eta alpha h beta gamma f heta halpha hh hbeta
    hgamma hfm hfb mu s] with label hp
  intro t ht
  have hg : Measurable (gamma label.1) := hgamma.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable (Function.uncurry (f label.1)) :=
    hfm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hb : ∀ u ∈ Ioo (s : ℝ) (t : ℝ), ∀ z, ‖f label.1 u z‖ ≤ beta := by
    intro u hu z
    exact hfb _ _ _ ⟨s.property.1.trans hu.1.le,hu.2.le.trans t.property.2⟩
  have hpI : ∀ u ∈ Ioo (s : ℝ) (t : ℝ),
      Integrable (transportDensity d eta alpha (gamma label.1) s (r label) u) volume := by
    intro u hu
    exact (hp ⟨u,hu.1.le,hu.2.le.trans t.property.2⟩ hu.1).1
  have hpM : ∀ u ∈ Ioo (s : ℝ) (t : ℝ),
      (∫ z, |transportDensity d eta alpha (gamma label.1) s (r label) u z|) ≤ 1 := by
    intro u hu
    have hpu := hp ⟨u,hu.1.le,hu.2.le.trans t.property.2⟩ hu.1
    simp_rw [abs_of_nonneg (hpu.2.2 _)]
    exact hpu.2.1.le
  simpa only [one_mul] using integrable_physicalForward_triple_bound d heta halpha ht hbeta
    (show (0:ℝ) ≤ 1 by norm_num) (gamma label.1) (f label.1) hg hf hb
    (transportDensity d eta alpha (gamma label.1) s (r label))
    (measurable_prefixStateDensity_physical eta alpha h beta gamma f halpha hh hbeta hgamma hfm hfb mu s label)
    hpI hpM

end SqrtDiffusion.Algorithm.V3General
