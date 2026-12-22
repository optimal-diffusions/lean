import SqrtDiffusion.CurrentUpper.SourceNumericalGate

/-! The two actual error sources at one fresh source node, under the
measurable numerical gate. This is an unconditional unnormalized bound. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open scoped ENNReal
variable {ι : Type} [Fintype ι] {History : Type*} [MeasurableSpace History]
local notation "E" => EuclideanSpace ℝ ι

theorem source_node_gate_error_bound (μ : Measure History) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ)
    {a ell c C D L Cflat threshold esc : ℝ} (ha : 0<a) (hell : 2≤ell)
    (hc : 0<c) (hC : 0≤C) (hD : 1≤D) (hL : 1≤L) (hthreshold : 0<threshold)
    (barX x β : History → E) (hb : Measurable barX) (hx : Measurable x) (hβ : Measurable β)
    (hnom : μ.map barX≤SqrtDiffusion.Channel.outputLaw prior u)
    (hsmall : a≤posteriorShiftPrecisionConstant c C/(ell*D))
    (hscale : (posteriorShiftErrorConstant c C+1)*Real.sqrt (a*ell)*L≤threshold/3)
    (learned : E → E) (hLearned : Measurable learned)
    (hrisk : (∫⁻ y,ENNReal.ofReal (‖learned y-SqrtDiffusion.Channel.posteriorMean prior
      (u+Real.log (queryScale a)) y‖^2) ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)))≤ENNReal.ofReal (esc^2)) :
    let gate := sourceNumericalGate prior u a ell c C D L Cflat barX x β
    let prev := μ.restrict gate
    (prev.prod (stdGaussian E)) {p | 2*threshold<‖(queryScale a)⁻¹ •
      learned (estimateQuery a (x p.1) (β p.1) p.2)-SqrtDiffusion.Channel.posteriorMean prior u (x p.1)‖}≤
      prev univ*(ENNReal.ofReal (Real.exp (-gaussianComparisonRate Cflat*ell))+ENNReal.ofReal (3:ℝ)^(-ell))+
      ENNReal.ofReal (gaussianComparisonConstant Cflat)*(ENNReal.ofReal (esc^2)/ENNReal.ofReal (threshold^2)) := by
  intro gate prev
  have hm := measurableSet_sourceNumericalGate prior u a ell c C D L Cflat barX x β hb hx hβ
  have hmem : ∀ᵐ h ∂prev,h∈gate := ae_restrict_mem hm
  have hd : ∀ᵐ h ∂prev,ell*(‖x h-barX h‖^2/a)≤Cflat := hmem.mono fun _ hh => hh.1
  have hp : ∀ᵐ h ∂prev,ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2)≤Cflat :=
    hmem.mono fun _ hh => hh.2.1
  have ht : ∀ᵐ h ∂prev,a*Matrix.trace (channelCovarianceMatrix prior u (barX h))≤Cflat :=
    hmem.mono fun _ hh => hh.2.2.1
  have hgood : ∀ᵐ h ∂prev,
      ‖β h-SqrtDiffusion.Channel.posteriorMean prior u (x h)‖≤C*Real.sqrt D ∧
      Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (x h) y‖^2))
        (SqrtDiffusion.Channel.posterior prior u (x h)) ∧
      (∫ y,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (x h) y‖^2)
        ∂SqrtDiffusion.Channel.posterior prior u (x h))≤Real.exp (C*D) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x h)))≤L := by
    filter_upwards [hmem] with h hh
    have he := sourceRadialBudget_spec prior c u (x h) (C*D) hh.2.2.2.2.1
    exact ⟨hh.2.2.2.1,he.1,he.2,hh.2.2.2.2.2⟩
  have hn : prev.map barX≤SqrtDiffusion.Channel.outputLaw prior u :=
    (Measure.map_mono Measure.restrict_le_self hb).trans hnom
  have hOracle := source_node_oracle_tail prev prior u ha (by linarith only [hell]) hthreshold
    barX (fun h => x h-barX h) β hb (hx.sub hb) hβ hd hp ht hn learned hLearned hrisk
  have hShift := source_node_shift_history_tail prev prior u hc hC hD ha hell hL hthreshold
    x β hx hβ hsmall hscale hgood
  have hquery : displacedEstimateQuery a barX (fun h => x h-barX h) β=
      fun p : History×E => estimateQuery a (x p.1) (β p.1) p.2 := by
    funext p
    simp only [displacedEstimateQuery,add_sub_cancel]
  rw [hquery] at hOracle
  let badO := {p : History×E | threshold<‖(queryScale a)⁻¹ •
    (learned (estimateQuery a (x p.1) (β p.1) p.2)-SqrtDiffusion.Channel.posteriorMean prior
      (u+Real.log (queryScale a)) (estimateQuery a (x p.1) (β p.1) p.2))‖}
  let badS := {p : History×E | threshold<‖exactEstimateAtAnchor prior u a (x p.1) (β p.1) p.2-
    SqrtDiffusion.Channel.posteriorMean prior u (x p.1)‖}
  have hsub : {p : History×E | 2*threshold<‖(queryScale a)⁻¹ •
      learned (estimateQuery a (x p.1) (β p.1) p.2)-SqrtDiffusion.Channel.posteriorMean prior u (x p.1)‖} ⊆badO∪badS := by
    intro p hp
    change 2*threshold<‖(queryScale a)⁻¹ • learned (estimateQuery a (x p.1) (β p.1) p.2)-
      SqrtDiffusion.Channel.posteriorMean prior u (x p.1)‖ at hp
    by_contra hnot
    have ho : ¬p∈badO := fun hh => hnot (Or.inl hh)
    have hs : ¬p∈badS := fun hh => hnot (Or.inr hh)
    have ho' : ‖(queryScale a)⁻¹ •
        (learned (estimateQuery a (x p.1) (β p.1) p.2)-SqrtDiffusion.Channel.posteriorMean prior
          (u+Real.log (queryScale a)) (estimateQuery a (x p.1) (β p.1) p.2))‖≤threshold := not_lt.1 ho
    have hs' : ‖exactEstimateAtAnchor prior u a (x p.1) (β p.1) p.2-
        SqrtDiffusion.Channel.posteriorMean prior u (x p.1)‖≤threshold := not_lt.1 hs
    have he : (queryScale a)⁻¹ • learned (estimateQuery a (x p.1) (β p.1) p.2)-
        SqrtDiffusion.Channel.posteriorMean prior u (x p.1)=
        (queryScale a)⁻¹ • (learned (estimateQuery a (x p.1) (β p.1) p.2)-
          SqrtDiffusion.Channel.posteriorMean prior (u+Real.log (queryScale a)) (estimateQuery a (x p.1) (β p.1) p.2))+
        (exactEstimateAtAnchor prior u a (x p.1) (β p.1) p.2-SqrtDiffusion.Channel.posteriorMean prior u (x p.1)) := by
      unfold exactEstimateAtAnchor
      rw [smul_sub]
      abel
    rw [he] at hp
    have hb := (norm_add_le _ _).trans (add_le_add ho' hs')
    exact (by linarith only [hp,hb])
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hOracle hShift).trans_eq ?_))
  rw [mul_add]
  ac_rfl

end SqrtDiffusion.CurrentUpper
