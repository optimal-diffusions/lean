import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- The literal terminal channel, rescaled into the coordinates of the
returned sample, is the law of X₀+√δ G. -/
theorem persistence_rescaled_terminal (π₀ : Measure E) {δ b : ℝ} (hδ : 0<δ)
    (endTime : b= -log δ/2) :
    (outputLaw π₀ b).map (fun z => sqrt δ • z)=
      (π₀.prod (stdGaussian E)).map (fun z => z.1+sqrt δ • z.2) := by
  have expb : sqrt δ * exp b=1 := by
    rw [endTime,neg_div,exp_neg,exp_half,exp_log hδ,mul_inv_cancel₀ (sqrt_pos.mpr hδ).ne']
  rw [outputLaw,scaledOutput,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply,smul_add,smul_smul,expb,one_smul]

/-- Instantiate the terminal law on any common history whose last state
agrees almost surely with the physical endpoint on the joint realization. -/
theorem persistence_history_terminal {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {X : Type*} [MeasurableSpace X] (π₀ : Measure E) {δ b : ℝ} (hδ : 0<δ) (endTime : b= -log δ/2)
    {R : Measure Ω} {P : Measure X} {Hlaw : Measure H}
    {noise : Ω→X} {hist : Ω→H} (hnoise : MeasurePreserving noise R P)
    (hhist : MeasurePreserving hist R Hlaw) {endState : X→E} (hs : Measurable endState)
    (marginal : P.map endState=outputLaw π₀ b) {out : H→E} (hout : Measurable out)
    (coord : ∀ᵐ ω ∂R,out (hist ω)=sqrt δ • endState (noise ω)) :
    Hlaw.map out=(π₀.prod (stdGaussian E)).map (fun z => z.1+sqrt δ • z.2) := by
  rw [←persistence_rescaled_terminal π₀ hδ endTime,←marginal,←hnoise.map_eq,←hhist.map_eq,
    Measure.map_map hout hhist.measurable,Measure.map_map hs hnoise.measurable,
    Measure.map_map (by fun_prop) (hs.comp hnoise.measurable)]
  exact Measure.map_congr coord

/-- The coordinate identity between the physical site's clock and a peer
uniform panel indexed by [0,N]. -/
theorem persistence_panel_clock (a U : ℝ) (N i : ℕ) :
    site a (U/N) i=a+(i:ℝ)*(((a+U)-a)/N) := by simp [site]

end SqrtDiffusion.November
