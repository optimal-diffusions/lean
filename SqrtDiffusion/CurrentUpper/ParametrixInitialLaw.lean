import SqrtDiffusion.CurrentUpper.ParametrixTarget
import SqrtDiffusion.Simulation.PhysicalBlock.PhysicalBlockTarget
import SqrtDiffusion.Simulation.PhysicalBlock.PhysicalGrid

/-! The independently constructed physical target has the required forward
density from the zero prefix. No density premise is left to a source caller. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal RealInnerProductSpace

/-- Conditioning on an almost surely fixed observation leaves the actual law. -/
theorem condDistrib_at_ae_constant {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Y : Ω → B) (a : A)
    (hX : Measurable X) (hY : Measurable Y) (ha : X=ᵐ[μ] fun _ => a) :
    condDistrib Y X μ a=μ.map Y := by
  have hm : μ.map X=Measure.dirac a := by rw [Measure.map_congr ha]; simp
  have hc := condDistrib_comp_map (μ := μ) hX.aemeasurable hY.aemeasurable
  rw [hm] at hc
  change (Measure.dirac a).bind (condDistrib Y X μ)=_ at hc
  rwa [Measure.dirac_bind (Kernel.measurable _)] at hc

section Physical
variable {d : ℕ} {eta alpha H beta : ℝ}
variable (heta : 0<eta) (halpha : 0≤alpha) (hH : 0<H) (hb : 0≤beta)
variable (gamma : ℝ → E d) (f : ℝ → E d → E d)
variable (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
variable (hfb : ∀ u z,‖f u z‖≤beta)
local notation "G" => (fun _ : Unit => gamma)
local notation "F" => (fun _ : Unit => f)
local notation "hG" => hg.comp (measurable_snd : Measurable (Prod.snd : Unit × ℝ → ℝ))
local notation "hF" => Measurable.comp hf (Measurable.prodMk (Measurable.comp measurable_snd measurable_fst) measurable_snd)
local notation "hfw" => (fun (_ : Unit) u z (_ : u∈Icc (0:ℝ) H) => hfb u z)
local notation "Hc" => bdClock alpha H
local notation "hHc" => bdClock_nonneg halpha hH.le
local notation "D" => reducedDrift alpha H G F
local notation "hDm" => measurable_reducedDrift alpha H G F hG hF
local notation "hDb" => norm_reducedDrift_le halpha hb G F hfw
local notation "Q" => genTilt eta Hc beta D hHc hb hDm hDb (Measure.dirac ())
local notation "Theta" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hb (Real.sqrt_nonneg (2*eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc beta D hDb
local notation "cut" => physicalPrefixCut halpha (physStart hH.le)
local notation "r" => prefixClockStateDensity hHc (Measure.dirac ()) Theta hprog hK hbound 1
  (Real.sqrt (2*eta)) cut eta
attribute [local instance] isProbabilityMeasure_genTilt
include heta halpha hH hb hg hf hfb

theorem physical_initial_prefix_law :
    (Q).map (prefixObservation cut)=Measure.dirac ((),(0 : VectorPath 0 (cut).val (Fin d))) := by
  have hc0 : (cut).val=0 := by simp [physicalPrefixCut,bdClock_at_zero]
  have hz := prefixObservation_blockStart_ae eta alpha H beta G F halpha hH.le hb hG hF
    (fun _ u z => hfb u z) (Measure.dirac ())
  have he : (id : Unit × VectorPath 0 (cut).val (Fin d) → _)=ᵐ[(Q).map (prefixObservation cut)]
      fun _ => ((),(0 : VectorPath 0 (cut).val (Fin d))) := by
    filter_upwards [hz] with label hl
    apply Prod.ext (Subsingleton.elim _ _)
    have hs : Real.sqrt (2*eta)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hzero := (smul_eq_zero.mp hl).resolve_left hs
    apply ContinuousMap.ext
    intro u
    have hu : u=⟨(cut).val,(cut).property.1,le_rfl⟩ := by
      apply Subtype.ext
      have hup := u.property
      change u.val=(cut).val
      exact le_antisymm hup.2 (by linarith only [hup.1,hc0])
    rw [hu]
    exact hzero
  calc
    _=((Q).map (prefixObservation cut)).map id := (Measure.map_id).symm
    _=((Q).map (prefixObservation cut)).map (fun _ => ((),(0 : VectorPath 0 (cut).val (Fin d)))) :=
      Measure.map_congr he
    _=_ := by simp

/-- Existence of a genuine jointly measurable forward density for the actual
unconditional target, derived from its actual zero-prefix disintegration. -/
theorem exists_physical_target_density :
    ∃ density : ℝ → E d → ℝ,
      Measurable (Function.uncurry density) ∧
      (∀ t∈Ioc (0:ℝ) H,Integrable (density t) volume ∧ (∫ z,|density t z|)≤1 ∧
        (∀ y,0≤density t y)) ∧
      (∀ t∈Ioc (0:ℝ) H,∀ᵐ y ∂volume,density t y=referenceDensity d eta alpha gamma 0 t (gamma 0) y+
        physicalForwardOperator d eta alpha gamma f density 0 t y) ∧
      (Q).map (fun v => PhysicalBlock.bdPhysState halpha hH.le le_rfl G eta v H)=
        volume.withDensity (fun y => ENNReal.ofReal (density H y)) := by
  let label : Unit × VectorPath 0 (cut).val (Fin d) := ((),0)
  let density := transportDensity d eta alpha gamma 0 (r label)
  have hprefix := physical_initial_prefix_law heta halpha hH hb gamma f hg hf hfb
  have heq := prefixStateDensity_physical_block_forward_equation eta alpha H beta G F
    heta halpha hH.le hb hG hF (fun _ u z => hfb u z) (Measure.dirac ())
  have hp := prefixStateDensity_physical_block_properties eta alpha H beta G F
    heta halpha hH.le hb hG hF (fun _ u z => hfb u z) (Measure.dirac ())
  have hlaw := prefixStateDensity_physical_endpoint_law eta alpha H beta G F
    heta halpha hH.le hb hG hF hfw (Measure.dirac ()) (physStart hH.le)
  rw [hprefix] at heq hp hlaw
  simp only [ae_dirac_eq,Filter.eventually_pure] at heq hp hlaw
  have heq0 := heq
  have hp0 := hp
  have hlaw0 := hlaw
  refine ⟨density,measurable_prefixStateDensity_physical_block eta alpha H beta G F
    halpha hH.le hb hG hF (fun _ u z => hfb u z) (Measure.dirac ()) label,hp0,heq0,?_⟩
  have hObs : prefixObservation cut=ᵐ[Q] fun _ => label := by
    apply ae_of_ae_map (μ := Q) (f := prefixObservation cut) (p := fun x => x=label)
      (measurable_prefixObservation cut).aemeasurable
    show ∀ᵐ x ∂(Q).map (prefixObservation cut),x=label
    rw [hprefix]
    simp [label]
  have hcond := condDistrib_at_ae_constant Q (prefixObservation cut) Prod.snd label
    (measurable_prefixObservation cut) measurable_snd hObs
  let Y : VectorPath 0 Hc (Fin d) → E d := fun path => fromReduced d alpha gamma H
    (Real.sqrt (2*eta) • path ⟨bdClock alpha H,bdClock_nonneg halpha hH.le,le_rfl⟩)
  have hYm : Measurable Y := by
    unfold Y fromReduced
    have hEval : Measurable (fun path : VectorPath 0 Hc (Fin d) =>
        path ⟨bdClock alpha H,bdClock_nonneg halpha hH.le,le_rfl⟩) := ContinuousMap.measurable_eval _
    have hs : Measurable (fun path : VectorPath 0 Hc (Fin d) => Real.sqrt (2*eta) •
        path ⟨bdClock alpha H,bdClock_nonneg halpha hH.le,le_rfl⟩) := hEval.const_smul (Real.sqrt (2*eta))
    exact measurable_const.add (hs.const_smul (Real.exp (-alpha*H)))
  have hden := hlaw0 ⟨H,hH.le,le_rfl⟩ hH
  change volume.withDensity (fun y => ENNReal.ofReal (density H y))=
    (condDistrib Prod.snd (prefixObservation cut) Q label).map Y at hden
  rw [hcond,Measure.map_map hYm measurable_snd] at hden
  convert hden.symm using 1
  congr 1
  funext v
  simp only [PhysicalBlock.bdPhysState,PhysicalBlock.bdPhysNode,
    projIcc_of_mem hH.le ⟨hH.le,le_rfl⟩,Y,Function.comp_def,fromReduced]

end Physical
end SqrtDiffusion.CurrentUpper
