import SqrtDiffusion.CurrentUpper.ParametrixInitialLaw

/-! Sharp TV for the actual physical target; all forward-density and smallness
hypotheses are derived from the original single-block drift budget. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal RealInnerProductSpace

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
attribute [local instance] isProbabilityMeasure_genTilt
include heta halpha hH hb hg hf hfb

/-- The original smallness gate yields the manuscript's sharp TV rate for the
actual unconditional physical target and the literal physical output law. -/
theorem parametrix_physical_target_tv (n : ℕ) (hn : 1≤n)
    (hbudget : beta^2*H/eta*((n:ℝ)+1)≤1/128) :
    let P := (Q).map (fun v => PhysicalBlock.bdPhysState halpha hH.le le_rfl G eta v H)
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (PhysicalBlock.measurable_bdPhysState halpha hH.le le_rfl hG eta H).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure (outputLaw d n f eta alpha H gamma) :=
      isProbabilityMeasure_outputLaw d n f hf eta alpha H gamma hg
    totalVariationDistance P (outputLaw d n f eta alpha H gamma)≤(1/2:ℝ)^(n+1) := by
  intro P _ _
  obtain ⟨density,hm,hprops,heq,hlaw⟩ := exists_physical_target_density heta halpha hH hb gamma f hg hf hfb
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hp : 2≤2*((n:ℝ)+1) := by linarith only [hn']
  have hb1 : beta^2*H/eta*(2*((n:ℝ)+1))≤1/50 := by nlinarith only [hbudget]
  have hs : 2*beta^2*H/eta≤1/128 := by
    have hz : 0≤beta^2*H/eta := by positivity
    have hmul := mul_le_mul_of_nonneg_left (show (2:ℝ)≤(n:ℝ)+1 by linarith only [hn']) hz
    calc
      _=(beta^2*H/eta)*2 := by ring
      _≤_ := hmul.trans hbudget
  have hsmall := momentFactor_le_fifth_of_budget heta hH.le hb hp hb1
  exact physicalTarget_to_output_tv_sharp d n f hf hb hfb heta halpha hH gamma hg hsmall hs
    density hm (fun t ht => (hprops t ht).1) (fun t ht => (hprops t ht).2.1) heq
    P (Eventually.of_forall (hprops H ⟨hH,le_rfl⟩).2.2) hlaw

end Physical
end SqrtDiffusion.CurrentUpper
