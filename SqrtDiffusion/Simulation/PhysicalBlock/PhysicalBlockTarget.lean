import SqrtDiffusion.Algorithm.V3GeneralPhysicalForward
import SqrtDiffusion.Simulation.PhysicalBlock.PhysicalPairing
import SqrtDiffusion.Simulation.PhysicalBlock.BlockGuide

/-!
# The target of one physical block: starting time zero and the re-centred guide

`PhysicalPairing` proves the tested-level pairing, the geometric remainder bound
and the infinite-order limit for any density family `p` satisfying four interface
conditions, among them the physical forward equation

  `p t = referenceDensity .. gamma 0 t (gamma 0) + physicalForwardOperator .. p 0 t`

whose order-zero term is started at `gamma 0`, matching
`PhysicalTime.finiteParametrix`, which hardcodes starting time `0` and starting
state `gamma 0`.

`V3General.prefixStateDensity_physical_forward_equation` supplies that equation,
but at a general physical cut `s`, with the starting state read off the retained
prefix path as `fromReduced .. s (√(2 eta) • label.2 (cut s))`. This file
specializes it to `s = 0` and identifies the starting state with `gamma 0`: the
retained prefix of the cut at physical time `0` is the clock-zero cut, where the
tilted Brownian coordinate vanishes (`V3General.brownianBaseline_initial_ae`),
and `fromReduced .. 0 0 = gamma 0`.

The three remaining interface conditions are discharged at the same point from
`V3General.measurable_prefixStateDensity_physical` and
`V3General.prefixStateDensity_physical_properties`, repackaged from
`∀ t : Icc 0 h, 0 < t` to `∀ t ∈ Ioc 0 h`.

The last section carries the specialization over to the re-centred block guide
of `BlockGuide`. On a block starting at absolute physical time `a` in state `x`,
`blockGuide d alpha gammaG a x 0 = x`, so the order-zero reference density of the
forward equation is started at the block's own starting state.

Nothing here is new analysis: the drift bound is the global one supplied by
`physCut`, and every conclusion is an instance of a result cited above.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace SqrtDiffusion.Simulation.PhysicalTime

open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
open OneCoin
open scoped ENNReal RealInnerProductSpace

/-- The starting point of a physical block: physical time `0`. -/
abbrev physStart {h : ℝ} (hh : 0 ≤ h) : Icc (0:ℝ) h := ⟨0, le_rfl, hh⟩

@[simp] theorem physStart_val {h : ℝ} (hh : 0 ≤ h) : (physStart hh : ℝ) = 0 := rfl

section Specialization

variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta alpha h beta : ℝ)
variable (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
variable (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
variable (hgamma : Measurable (fun p : H × ℝ => gamma p.1 p.2))
variable (hfm : Measurable (fun p : (H × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hfb : ∀ l u x, ‖f l u x‖ ≤ beta)
variable (mu : Measure H) [IsProbabilityMeasure mu]

local notation "Hc" => bdClock alpha h
local notation "hHc" => bdClock_nonneg halpha hh
local notation "D" => reducedDrift alpha h gamma f
local notation "hDm" => measurable_reducedDrift alpha h gamma f hgamma hfm
local notation "hfw" => (fun (l : H) (u : ℝ) (y : E d) (_ : u ∈ Icc (0:ℝ) h) => hfb l u y)
local notation "hDb" => norm_reducedDrift_le halpha hbeta gamma f hfw
local notation "Theta" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hbeta (Real.sqrt_nonneg (2*eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc beta D hDb
local notation "Q" => genTilt eta Hc beta D hHc hbeta hDm hDb mu
attribute [local instance] isProbabilityMeasure_genTilt
local notation "s0" => physStart hh
local notation "cut" => physicalPrefixCut halpha s0
local notation "r" => prefixClockStateDensity hHc mu Theta hprog hK hbound 1
  (Real.sqrt (2*eta)) cut eta

include heta halpha hh hbeta hgamma hfm hfb

omit heta in
/-- At the physical cut of starting time `0` the retained prefix path carries no
information: its value at its own right endpoint vanishes under the tilt. This is
`V3General.brownianBaseline_initial_ae` read through `prefixObservation`, using
`bdClock alpha 0 = 0`. -/
theorem prefixObservation_blockStart_ae :
    ∀ᵐ label ∂(Q).map (prefixObservation cut),
      Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩ = 0 := by
  have hev : Measurable (fun label : H × VectorPath 0 ((cut : Icc (0:ℝ) Hc)).val (Fin d) =>
      label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩) :=
    (ContinuousMap.measurable_eval
      (⟨(cut).val,(cut).property.1,le_rfl⟩ :
        Icc (0:ℝ) ((cut : Icc (0:ℝ) Hc)).val)).comp measurable_snd
  have hm : Measurable (fun label : H × VectorPath 0 ((cut : Icc (0:ℝ) Hc)).val (Fin d) =>
      Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩) :=
    hev.const_smul (Real.sqrt (2*eta))
  have hms : MeasurableSet {label : H × VectorPath 0 ((cut : Icc (0:ℝ) Hc)).val (Fin d) |
      Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩ = 0} :=
    hm (measurableSet_singleton (0 : E d))
  rw [ae_map_iff (measurable_prefixObservation _).aemeasurable hms]
  filter_upwards [brownianBaseline_initial_ae eta Hc beta D hHc hbeta hDm hDb mu] with w hw
  have hsub : (⟨(cut).val,(cut).property.1,(cut).property.2⟩ : Icc (0:ℝ) Hc) =
      ⟨0,le_rfl,hHc⟩ := Subtype.ext (bdClock_at_zero alpha)
  change Real.sqrt (2*eta) • w.2 ⟨(cut).val,(cut).property.1,(cut).property.2⟩ = 0
  rw [hsub]
  simpa only [genBaseline,brownianValue] using hw

omit heta in
/-- The V3 starting state at the cut of physical time `0` is the guide's own
value `gamma 0`, the starting state hardcoded by `PhysicalTime.finiteParametrix`. -/
theorem fromReduced_blockStart_ae :
    ∀ᵐ label ∂(Q).map (prefixObservation cut),
      fromReduced d alpha (gamma label.1) 0
        (Real.sqrt (2*eta) • label.2 ⟨(cut).val,(cut).property.1,le_rfl⟩) =
        gamma label.1 0 := by
  filter_upwards [prefixObservation_blockStart_ae eta alpha h beta gamma f halpha hh hbeta
    hgamma hfm hfb mu] with label hlabel
  rw [hlabel, fromReduced]
  simp

/-- Starting-time specialization of the literal physical forward equation. The
order-zero reference density is started at `gamma label.1 0`, exactly the
starting state of `PhysicalTime.finiteParametrix`, and the time range is the
`Ioc 0 h` used by `PhysicalPairing`. -/
theorem prefixStateDensity_physical_block_forward_equation :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) h,
      ∀ᵐ y ∂(volume : Measure (E d)),
        transportDensity d eta alpha (gamma label.1) 0 (r label) t y =
          referenceDensity d eta alpha (gamma label.1) 0 t (gamma label.1 0) y +
          physicalForwardOperator d eta alpha (gamma label.1) (f label.1)
            (transportDensity d eta alpha (gamma label.1) 0 (r label)) 0 t y := by
  filter_upwards [prefixStateDensity_physical_forward_equation eta alpha h beta gamma f
      heta halpha hh hbeta hgamma hfm hfw mu s0,
    fromReduced_blockStart_ae eta alpha h beta gamma f halpha hh hbeta hgamma hfm hfb mu]
    with label heq hstart
  intro t ht
  filter_upwards [heq ⟨t,ht.1.le,ht.2⟩ ht.1] with y hy
  refine hy.trans ?_
  rw [hstart]

omit heta in
/-- Measurability of the specialized target family, the `hp` interface condition
of `PhysicalPairing`. -/
theorem measurable_prefixStateDensity_physical_block
    (label : H × VectorPath 0 ((cut : Icc (0:ℝ) Hc)).val (Fin d)) :
    Measurable (Function.uncurry
      (transportDensity d eta alpha (gamma label.1) 0 (r label))) :=
  measurable_prefixStateDensity_physical eta alpha h beta gamma f halpha hh hbeta
    hgamma hfm hfw mu s0 label

/-- Integrability, unit mass and non-negativity of the specialized target family
on `Ioc 0 h`: the `hpI` and `hpM` interface conditions of `PhysicalPairing`. -/
theorem prefixStateDensity_physical_block_properties :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) h,
      Integrable (transportDensity d eta alpha (gamma label.1) 0 (r label) t) volume ∧
      (∫ z, |transportDensity d eta alpha (gamma label.1) 0 (r label) t z|) ≤ 1 ∧
      (∀ y, 0 ≤ transportDensity d eta alpha (gamma label.1) 0 (r label) t y) := by
  filter_upwards [prefixStateDensity_physical_properties eta alpha h beta gamma f
    heta halpha hh hbeta hgamma hfm hfw mu s0] with label hp
  intro t ht
  obtain ⟨hi,hm,hn⟩ := hp ⟨t,ht.1.le,ht.2⟩ ht.1
  refine ⟨hi, ?_, hn⟩
  simp_rw [abs_of_nonneg (hn _)]
  exact hm.le

/-- Geometric remainder bound for the tested parametrix expansion of the actual
physical block target. This is `tested_parametrix_remainder` applied at the
specialized point; no interface condition is left to the consumer. -/
theorem tested_parametrix_remainder_physical_block (N : ℕ) :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) h,
      ∀ phi : E d → ℝ, Measurable phi → ∀ L : ℝ, (∀ y, |phi y| ≤ L) →
        |(∫ y, phi y * transportDensity d eta alpha (gamma label.1) 0 (r label) t y) -
          ∑ n ∈ Finset.range N,
            finiteParametrix d (f label.1) eta alpha (gamma label.1) n t phi| ≤
          L * (beta * Real.sqrt (2*h/eta))^N := by
  filter_upwards [prefixStateDensity_physical_block_forward_equation eta alpha h beta gamma f
      heta halpha hh hbeta hgamma hfm hfb mu,
    prefixStateDensity_physical_block_properties eta alpha h beta gamma f
      heta halpha hh hbeta hgamma hfm hfb mu] with label hfwd hprop
  exact tested_parametrix_remainder d heta halpha hbeta (gamma label.1)
    (hgamma.comp (measurable_const.prodMk measurable_id)) (f label.1)
    (hfm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (fun u z => hfb label.1 u z) _
    (measurable_prefixStateDensity_physical_block eta alpha h beta gamma f halpha hh hbeta
      hgamma hfm hfb mu label)
    (fun u hu => (hprop u hu).1) (fun u hu => (hprop u hu).2.1) hfwd N

/-- Infinite-order limit for the actual sampler on one physical block: under the
physical smallness condition the summed signed estimator converges to the tested
physical block target. -/
theorem tendsto_seedCoefficient_sum_physical_block
    (hsmall : beta * Real.sqrt (2*h/eta) < 1) :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) h,
      ∀ phi : E d → ℝ, Measurable phi → ∀ L : ℝ, (∀ y, |phi y| ≤ L) →
        Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (m+1), ∫ q,
            seedCoefficient d m n (f label.1) eta alpha t (gamma label.1) q *
              phi (proposalEndpoint d m (f label.1) eta alpha t (gamma label.1) q)
            ∂seedLaw d m)
          atTop
          (nhds (∫ y, phi y *
            transportDensity d eta alpha (gamma label.1) 0 (r label) t y)) := by
  filter_upwards [prefixStateDensity_physical_block_forward_equation eta alpha h beta gamma f
      heta halpha hh hbeta hgamma hfm hfb mu,
    prefixStateDensity_physical_block_properties eta alpha h beta gamma f
      heta halpha hh hbeta hgamma hfm hfb mu] with label hfwd hprop
  intro t ht phi hphi L hb
  exact tendsto_seedCoefficient_sum d heta halpha hbeta hsmall (gamma label.1)
    (hgamma.comp (measurable_const.prodMk measurable_id)) (f label.1)
    (hfm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (fun u z => hfb label.1 u z) _
    (measurable_prefixStateDensity_physical_block eta alpha h beta gamma f halpha hh hbeta
      hgamma hfm hfb mu label)
    (fun u hu => (hprop u hu).1) (fun u hu => (hprop u hu).2.1) hfwd t ht phi hphi L hb

end Specialization

section BlockGuideStart

variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta alpha h beta a : ℝ)
variable (gammaG : ℝ → E d) (x : H → E d) (f : H → ℝ → E d → E d)
variable (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
variable (hgammaG : Measurable gammaG) (hx : Measurable x)
variable (hfm : Measurable (fun p : (H × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hfb : ∀ l u y, ‖f l u y‖ ≤ beta)
variable (mu : Measure H) [IsProbabilityMeasure mu]

local notation "G" => (fun (l : H) (u : ℝ) => blockGuide d alpha gammaG a (x l) u)
local notation "hG" => (measurable_blockGuide_comp d alpha hgammaG
  (measurable_const : Measurable (fun _ : H × ℝ => a)) (hx.comp measurable_fst) measurable_snd)
local notation "Hc" => bdClock alpha h
local notation "hHc" => bdClock_nonneg halpha hh
local notation "D" => reducedDrift alpha h G f
local notation "hDm" => measurable_reducedDrift alpha h G f hG hfm
local notation "hfw" => (fun (l : H) (u : ℝ) (y : E d) (_ : u ∈ Icc (0:ℝ) h) => hfb l u y)
local notation "hDb" => norm_reducedDrift_le halpha hbeta G f hfw
local notation "Theta" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hbeta (Real.sqrt_nonneg (2*eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc beta D hDb
local notation "Q" => genTilt eta Hc beta D hHc hbeta hDm hDb mu
attribute [local instance] isProbabilityMeasure_genTilt
local notation "s0" => physStart hh
local notation "cut" => physicalPrefixCut halpha s0
local notation "r" => prefixClockStateDensity hHc mu Theta hprog hK hbound 1
  (Real.sqrt (2*eta)) cut eta

include heta halpha hh hbeta hgammaG hx hfm hfb

/-- Guide re-centring identification. With the re-centred block guide of a block
starting at absolute physical time `a` in state `x label.1`, the V3 starting
state of the forward equation is the block's own starting state. -/
theorem prefixStateDensity_physical_blockGuide_forward_equation :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) h,
      ∀ᵐ y ∂(volume : Measure (E d)),
        transportDensity d eta alpha (G label.1) 0 (r label) t y =
          referenceDensity d eta alpha (G label.1) 0 t (x label.1) y +
          physicalForwardOperator d eta alpha (G label.1) (f label.1)
            (transportDensity d eta alpha (G label.1) 0 (r label)) 0 t y := by
  filter_upwards [prefixStateDensity_physical_block_forward_equation eta alpha h beta G f
    heta halpha hh hbeta hG hfm hfb mu] with label hlabel
  intro t ht
  filter_upwards [hlabel t ht] with y hy
  simpa only [blockGuide_zero] using hy

end BlockGuideStart

end SqrtDiffusion.Simulation.PhysicalTime
