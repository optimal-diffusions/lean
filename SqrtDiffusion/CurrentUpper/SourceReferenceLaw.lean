import SqrtDiffusion.CurrentUpper.SourceTapeErrors
import SqrtDiffusion.Predictor.NovemberCausalPhysicalPrefix
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The source reference point has its exact unrestricted nominal law;
anchor risk is controlled under that initial law before any prefix gate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Diffusion
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem source_exact_reference_law (prior : Measure E) [IsProbabilityMeasure prior]
    {D s h t : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (hh : 0<h) (ht : t∈Icc (0:ℝ) h) :
    let ref := fun z => exactElapsed prior hD hm (le_add_of_nonneg_right (a:=s) hh.le) z t
    Measurable ref ∧ (SqrtDiffusion.Channel.outputLaw prior s).map ref=SqrtDiffusion.Channel.outputLaw prior (s+t) := by
  intro ref
  have hmem : s+t∈Icc s (s+h) := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have heq : ref=fun z => exactFlow prior hD hm (le_add_of_nonneg_right (a:=s) hh.le) z ⟨s+t,hmem⟩ := by
    funext z
    exact forcingExtension_of_mem _ _ hmem
  rw [heq]
  exact ⟨measurable_exactFlow_eval prior hD hm _ _,exactFlow_eval_law prior hD hm _ _⟩

theorem source_anchor_tail (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ)
    (learned : E → E) (hlearned : Measurable learned) {threshold esc : ℝ} (hthreshold : 0<threshold)
    (hrisk : (∫⁻ x,ENNReal.ofReal (‖learned x-SqrtDiffusion.Channel.posteriorMean prior u x‖^2)
      ∂SqrtDiffusion.Channel.outputLaw prior u)≤ENNReal.ofReal (esc^2)) :
    (SqrtDiffusion.Channel.outputLaw prior u) {x | threshold<‖learned x-SqrtDiffusion.Channel.posteriorMean prior u x‖}≤
      ENNReal.ofReal (esc^2)/ENNReal.ofReal (threshold^2) := by
  have hmean : Measurable (fun x : E => SqrtDiffusion.Channel.posteriorMean prior u x) :=
    (SqrtDiffusion.Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hloss : Measurable (fun x => ENNReal.ofReal (‖learned x-SqrtDiffusion.Channel.posteriorMean prior u x‖^2)) :=
    (hlearned.sub hmean).norm.pow_const 2 |>.ennreal_ofReal
  have hsub : {x | threshold<‖learned x-SqrtDiffusion.Channel.posteriorMean prior u x‖} ⊆
      {x | ENNReal.ofReal (threshold^2)≤ENNReal.ofReal (‖learned x-SqrtDiffusion.Channel.posteriorMean prior u x‖^2)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hthreshold.le hx.le 2)
  refine ((measure_mono hsub).trans (meas_ge_le_lintegral_div hloss.aemeasurable
    (by positivity : ENNReal.ofReal (threshold^2)≠0) ENNReal.ofReal_ne_top)).trans ?_
  exact ENNReal.div_le_div_right hrisk _

end SqrtDiffusion.CurrentUpper
