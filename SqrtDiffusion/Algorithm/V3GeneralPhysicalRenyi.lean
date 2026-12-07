import SqrtDiffusion.Algorithm.V3GeneralPhysicalForward
import SqrtDiffusion.Simulation.PhysicalBlock.ShiftedTargetRenyi

noncomputable section
set_option maxHeartbeats 1200000
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {H : Type*} [MeasurableSpace H]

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

/-- One actual raw-prefix conditional physical endpoint versus the literal
shifted/recentered sampler, with only the original physical-window drift bound. -/
theorem prefixEndpoint_physical_renyi_bound :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc (s : ℝ) h,
      (s : ℝ) < t.val → ∀ p : ℝ, 2 ≤ p →
      beta^2*(t.val-s.val)/eta*p ≤ 1/50 →
      2*beta^2*(t.val-s.val)/eta ≤ 1/128 → ∀ m : ℕ,
      let x := fromReduced d alpha (gamma label.1) s
        (Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩)
      let P := (condDistrib (Prod.snd : H × VectorPath 0 Hc (Fin d) → VectorPath 0 Hc (Fin d))
        (prefixObservation cut) Q label).map
        (fun path => fromReduced d alpha (gamma label.1) t
          (Real.sqrt (2*eta) • path
            ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
              monotone_bdClock halpha t.property.2⟩))
      let S := PhysicalTime.outputLaw d m (fun u y => f label.1 (s+u) y)
        eta alpha (t-s) (blockGuide d alpha (gamma label.1) s x)
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
        Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
          8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2) := by
  filter_upwards [prefixStateDensity_physical_forward_equation eta alpha h beta gamma f heta halpha hh hbeta hgamma hfm hfb mu s,
    prefixStateDensity_physical_properties eta alpha h beta gamma f heta halpha hh hbeta hgamma hfm hfb mu s,
    prefixStateDensity_physical_endpoint_law eta alpha h beta gamma f heta halpha hh hbeta hgamma hfm hfb mu s]
    with label heq hp hlaw
  intro t ht p hpo hbudget hsmall m
  let x := fromReduced d alpha (gamma label.1) s
    (Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩)
  let R := transportDensity d eta alpha (gamma label.1) s (r label)
  let Y := fun path : VectorPath 0 Hc (Fin d) => fromReduced d alpha (gamma label.1) t
    (Real.sqrt (2*eta) • path ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
      monotone_bdClock halpha t.property.2⟩)
  let P := (condDistrib (Prod.snd : H × VectorPath 0 Hc (Fin d) → VectorPath 0 Hc (Fin d))
    (prefixObservation cut) Q label).map Y
  have hY : Measurable Y := by
    unfold Y fromReduced
    exact measurable_const.add (((ContinuousMap.measurable_eval
      (⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
        monotone_bdClock halpha t.property.2⟩ : Icc (0:ℝ) Hc)).const_smul
      (Real.sqrt (2*eta))).const_smul (Real.exp (-alpha*(t:ℝ))))
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hf : Measurable (Function.uncurry (f label.1)) :=
    hfm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hg : Measurable (gamma label.1) := hgamma.comp (measurable_const.prodMk measurable_id)
  have hR : Measurable (Function.uncurry R) :=
    measurable_prefixStateDensity_physical eta alpha h beta gamma f halpha hh hbeta hgamma hfm hfb mu s label
  have htime (u : ℝ) (hu : u ∈ Ioc (s : ℝ) (s+(t-s))) :
      u ∈ Icc (s : ℝ) h := ⟨hu.1.le,by linarith [hu.2,t.property.2]⟩
  have hri : ∀ u ∈ Ioc (s : ℝ) (s+(t-s)), Integrable (R u) volume :=
    fun u hu => (hp ⟨u,htime u hu⟩ hu.1).1
  have hrb : ∀ u ∈ Ioc (s : ℝ) (s+(t-s)), (∫ y, |R u y|) ≤ 1 := by
    intro u hu
    have hpu := hp ⟨u,htime u hu⟩ hu.1
    simp_rw [show ∀ y, |R u y| = R u y from fun y => abs_of_nonneg (hpu.2.2 y)]
    exact hpu.2.1.le
  have hEq : ∀ u ∈ Ioc (s : ℝ) (s+(t-s)), ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      R u y = referenceDensity d eta alpha (gamma label.1) s u x y +
        physicalForwardOperator d eta alpha (gamma label.1) (f label.1) R s u y :=
    fun u hu => heq ⟨u,htime u hu⟩ hu.1
  have hpos : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ R (s+(t-s)) y := by
    simpa only [add_sub_cancel] using Eventually.of_forall (hp t ht).2.2
  have hmass : (∫ y, R (s+(t-s)) y) = 1 := by
    simpa only [add_sub_cancel] using (hp t ht).2.1
  have hTarget : P = volume.withDensity (fun y => ENNReal.ofReal (R (s+(t-s)) y)) := by
    simpa only [add_sub_cancel] using (hlaw t ht).symm
  exact shiftedTarget_to_output_renyi_bound d m (f label.1) hf beta p hbeta hpo
    heta halpha (sub_pos.mpr ht)
    (fun u hu y => hfb label.1 u y ⟨s.property.1.trans hu.1,by linarith [hu.2,t.property.2]⟩)
    (gamma label.1) hg x
    (momentFactor_le_fifth_of_budget heta (sub_pos.mpr ht).le hbeta hpo hbudget)
    hsmall R hR hri hrb hEq P hpos hmass hTarget

end SqrtDiffusion.Algorithm.V3General
