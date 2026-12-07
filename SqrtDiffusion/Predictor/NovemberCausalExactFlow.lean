import SqrtDiffusion.Diffusion.ReverseChannelMarginals

/-! Oracle-free probability-flow reference at eta=0. Its exact channel
marginal provides the nominal law used at the predictor's paid nodes. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D s b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (hsb : s ≤ b)

/-- The noiseless reverse drift path agrees with the probability-flow ODE.
No learned score or Gaussian query appears in this reference. -/
def exactFlow (z : E) : VectorPath s b ι :=
  reverseSolutionPath prior hD hm (eta := 0) (by norm_num) hsb (z,0)

theorem measurable_exactFlow : Measurable (exactFlow prior hD hm hsb) :=
  (measurable_reverseSolutionPath prior hD hm (eta := 0) (by norm_num) hsb).comp
    (measurable_id.prodMk measurable_const)

/-- The velocity of the exact flow in effective time is the posterior mean
in the source's scaled Gaussian channel. -/
theorem exactFlow_integral (z : E) (t : Icc s b) :
    exactFlow prior hD hm hsb z t = z +
      ∫ r in s..(t:ℝ), Channel.posteriorMean prior r
        (forcingExtension hsb (exactFlow prior hD hm hsb z) r) := by
  simpa [exactFlow, reverseDrift] using
    reverseSolutionPath_equation prior hD hm (eta := 0) (by norm_num) hsb (z,0) t

theorem exactFlow_initial (z : E) :
    exactFlow prior hD hm hsb z ⟨s,le_rfl,hsb⟩ = z :=
  reverseSolutionPath_initial prior hD hm (eta := 0) (by norm_num) hsb (z,0)

theorem measurable_exactFlow_eval (t : Icc s b) :
    Measurable (fun z => exactFlow prior hD hm hsb z t) :=
  (measurable_reverseSolutionPath_eval prior hD hm (eta := 0) (by norm_num) hsb t).comp
    (measurable_id.prodMk measurable_const)

/-- Source equation exact-flow-query-law, before any selector or
preceding-success restriction. -/
theorem exactFlow_eval_law (t : Icc s b) :
    (Channel.outputLaw prior s).map (fun z => exactFlow prior hD hm hsb z t) =
      Channel.outputLaw prior t := by
  have hzero (p : E × VectorPath s b ι) :
      reverseSolutionPath prior hD hm (eta := 0) (by norm_num) hsb p t =
      exactFlow prior hD hm hsb p.1 t := by
    obtain ⟨z,w⟩ := p
    rw [reverseSolutionPath_zero_eta prior hD hm hsb z w, exactFlow,
      reverseSolutionPath_zero_eta prior hD hm hsb z 0]
  have h := reverseSolutionPath_eval_law prior hD hm (eta := 0) (by norm_num) hsb t
  simp_rw [hzero] at h
  change (((Channel.outputLaw prior s).prod (vectorPathLaw hsb ι))).map
    ((fun z => exactFlow prior hD hm hsb z t) ∘ Prod.fst) = _ at h
  rw [← Measure.map_map (measurable_exactFlow_eval prior hD hm hsb t) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- A cache-bearing starting history needs only a dominated initial-state
marginal. It need not be independent of the start or further regularity gates. -/
theorem exactFlow_reference_law_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (z : X → E) (hz : Measurable z) (hstart : μ.map z ≤ Channel.outputLaw prior s)
    (t : Icc s b) :
    μ.map (fun x => exactFlow prior hD hm hsb (z x) t) ≤ Channel.outputLaw prior t := by
  have ht := measurable_exactFlow_eval prior hD hm hsb t
  change μ.map ((fun y => exactFlow prior hD hm hsb y t) ∘ z) ≤ _
  rw [← Measure.map_map ht hz, ← exactFlow_eval_law prior hD hm hsb t]
  exact Measure.map_mono hstart ht

end SqrtDiffusion.Predictor.NovemberCausal
