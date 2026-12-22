import SqrtDiffusion.CurrentUpper.SourceNodeShift
import SqrtDiffusion.CurrentUpper.SourceNodeOracle

/-! Integrating genuine fresh-noise posterior-shift tails over an arbitrary
unnormalized numerical prefix law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open scoped ENNReal
variable {ι : Type} [Fintype ι] {History : Type*} [MeasurableSpace History]
local notation "E" => EuclideanSpace ℝ ι

theorem source_node_shift_history_tail (μ : Measure History) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ)
    {c C D a p L threshold : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 1≤D)
    (ha : 0<a) (hp : 2≤p) (hL : 1≤L) (hthreshold : 0<threshold)
    (x β : History → E) (hx : Measurable x) (hβ : Measurable β)
    (hsmall : a≤posteriorShiftPrecisionConstant c C/(p*D))
    (hscale : (posteriorShiftErrorConstant c C+1)*Real.sqrt (a*p)*L≤threshold/3)
    (hgood : ∀ᵐ h ∂μ,
      ‖β h-SqrtDiffusion.Channel.posteriorMean prior u (x h)‖≤C*Real.sqrt D ∧
      Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (x h) y‖^2))
        (SqrtDiffusion.Channel.posterior prior u (x h)) ∧
      (∫ y,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (x h) y‖^2)
        ∂SqrtDiffusion.Channel.posterior prior u (x h))≤Real.exp (C*D) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x h)))≤L) :
    (μ.prod (stdGaussian E)) {h | threshold<‖exactEstimateAtAnchor prior u a (x h.1) (β h.1) h.2-
      SqrtDiffusion.Channel.posteriorMean prior u (x h.1)‖}≤μ univ*ENNReal.ofReal (3:ℝ)^(-p) := by
  let f := fun h : History×E => exactEstimateAtAnchor prior u a (x h.1) (β h.1) h.2-
    SqrtDiffusion.Channel.posteriorMean prior u (x h.1)
  have hquery : Measurable (fun h : History×E => estimateQuery a (x h.1) (β h.1) h.2) := by
    unfold estimateQuery
    have hx' : Measurable (fun h : History×E => x h.1) := hx.comp measurable_fst
    have hβ' : Measurable (fun h : History×E => β h.1) := hβ.comp measurable_fst
    have hg' : Measurable (Prod.snd : History×E → E) := measurable_snd
    have hA : Measurable (fun _ : History×E => a) := measurable_const
    have hI : Measurable (fun _ : History×E => (queryScale a)⁻¹) := measurable_const
    have hS : Measurable (fun _ : History×E => Real.sqrt a) := measurable_const
    exact hI.smul ((hx'.add (hA.smul hβ')).add (hS.smul hg'))
  have harg : Measurable (fun h : History×E => (u+Real.log (queryScale a),estimateQuery a (x h.1) (β h.1) h.2)) :=
    measurable_const.prodMk hquery
  have hm : Measurable (fun h : History×E => SqrtDiffusion.Channel.posteriorMean prior u (x h.1)) :=
    (SqrtDiffusion.Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  have hI : Measurable (fun _ : History×E => (queryScale a)⁻¹) := measurable_const
  have hf : Measurable f := (hI.smul ((SqrtDiffusion.Channel.measurable_posteriorMean prior).comp harg)).sub hm
  have hbad : MeasurableSet {h | threshold<‖f h‖} := measurableSet_lt measurable_const hf.norm
  change (μ.prod (stdGaussian E)) {h | threshold<‖f h‖}≤_
  rw [Measure.prod_apply hbad]
  calc
    _≤∫⁻ _ : History,ENNReal.ofReal (3:ℝ)^(-p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hgood] with h hh
      exact source_node_shift_tail prior u (x h) (β h) hc hC hD ha hp hL hthreshold
        hh.2.1 hh.2.2.1 hsmall hh.1 hh.2.2.2 hscale
    _=μ univ*ENNReal.ofReal (3:ℝ)^(-p) := by rw [lintegral_const,mul_comm]

end SqrtDiffusion.CurrentUpper
