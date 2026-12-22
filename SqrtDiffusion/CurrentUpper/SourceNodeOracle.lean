import SqrtDiffusion.CurrentUpper.GaussianComparison
import SqrtDiffusion.Oracle.AnchorAccuracy
import SqrtDiffusion.Channel.Averaging

/-! One fresh actual source score error under an unnormalized pre-draw
numerical gate, with explicit exponential and squared-score-error terms. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
variable {ι : Type} [Fintype ι] {History : Type*} [MeasurableSpace History]
local notation "E" => EuclideanSpace ℝ ι

theorem source_node_oracle_tail (μ : Measure History) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) {a ell Cflat threshold esc : ℝ}
    (ha : 0<a) (hell : 1≤ell) (hthreshold : 0<threshold)
    (barX Δ β : History → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hdispl : ∀ᵐ h ∂μ,ell*(‖Δ h‖^2/a)≤Cflat)
    (hproxy : ∀ᵐ h ∂μ,ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2)≤Cflat)
    (htrace : ∀ᵐ h ∂μ,a*Matrix.trace (channelCovarianceMatrix prior u (barX h))≤Cflat)
    (hnom : μ.map barX≤SqrtDiffusion.Channel.outputLaw prior u)
    (learned : E → E) (hLearned : Measurable learned)
    (hrisk : (∫⁻ y,ENNReal.ofReal (‖learned y-SqrtDiffusion.Channel.posteriorMean prior
      (u+Real.log (queryScale a)) y‖^2) ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)))≤ENNReal.ofReal (esc^2)) :
    (μ.prod (stdGaussian E)) {p | threshold<‖(queryScale a)⁻¹ •
      (learned (displacedEstimateQuery a barX Δ β p)-SqrtDiffusion.Channel.posteriorMean prior
        (u+Real.log (queryScale a)) (displacedEstimateQuery a barX Δ β p))‖}≤
      μ univ*ENNReal.ofReal (Real.exp (-gaussianComparisonRate Cflat*ell))+
      ENNReal.ofReal (gaussianComparisonConstant Cflat)*(ENNReal.ofReal (esc^2)/ENNReal.ofReal (threshold^2)) := by
  let M := max 1 Cflat
  have hM : 1≤M := le_max_left _ _
  have hM0 : 0<M := zero_lt_one.trans_le hM
  have hell0 : 0<ell := zero_lt_one.trans_le hell
  have hshift : ∀ᵐ h ∂μ,‖estimateHistoryShift prior u a barX Δ β h‖^2≤(4*M)/ell := by
    filter_upwards [hdispl,hproxy] with h hd hp
    have hb := query_shift_from_separate_margins a ha (Δ h) (β h) (SqrtDiffusion.Channel.posteriorMean prior u (barX h))
    apply (le_div_iff₀ hell0).2
    have ht := mul_le_mul_of_nonneg_right hb hell0.le
    change ‖queryComparisonShift a (Δ h) (β h) (SqrtDiffusion.Channel.posteriorMean prior u (barX h))‖^2*ell≤4*M
    nlinarith only [ht,hd,hp,le_max_right (1:ℝ) Cflat]
  let loss := fun y => ENNReal.ofReal (‖learned y-SqrtDiffusion.Channel.posteriorMean prior (u+Real.log (queryScale a)) y‖^2)
  have hloss : Measurable loss :=
    (hLearned.sub ((SqrtDiffusion.Channel.measurable_posteriorMean prior).comp
      (measurable_const.prodMk measurable_id))).norm.pow_const 2 |>.ennreal_ofReal
  have hnom' : μ.map barX≤ENNReal.ofReal (1:ℝ) • SqrtDiffusion.Channel.outputLaw prior u := by simpa only [ENNReal.ofReal_one,one_smul] using hnom
  have ht := causal_query_score_threshold μ prior u a ell (4*M) 1 M ha hell0 (by positivity) (by norm_num) hM0.le
    barX Δ β hx hΔ hβ hshift (htrace.mono (fun _ hh => hh.trans (le_max_right _ _))) hnom'
    loss hloss (by positivity : ENNReal.ofReal (threshold^2)≠0) ENNReal.ofReal_ne_top hrisk
  simp only [one_mul] at ht
  have hsub : {p | threshold<‖(queryScale a)⁻¹ •
      (learned (displacedEstimateQuery a barX Δ β p)-SqrtDiffusion.Channel.posteriorMean prior
        (u+Real.log (queryScale a)) (displacedEstimateQuery a barX Δ β p))‖} ⊆
      {p | ENNReal.ofReal (threshold^2)≤loss (displacedEstimateQuery a barX Δ β p)} := by
    intro p hp
    have hb := scaled_oracle_error_le ha.le (learned (displacedEstimateQuery a barX Δ β p)-
      SqrtDiffusion.Channel.posteriorMean prior (u+Real.log (queryScale a)) (displacedEstimateQuery a barX Δ β p))
    have hraw : threshold≤‖learned (displacedEstimateQuery a barX Δ β p)-
      SqrtDiffusion.Channel.posteriorMean prior (u+Real.log (queryScale a)) (displacedEstimateQuery a barX Δ β p)‖ := hp.le.trans hb
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hthreshold.le hraw 2)
  refine ((measure_mono hsub).trans ht).trans ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    unfold gaussianComparisonRate
    have he : -ell/(2*(4*M))=-(1/(8*M))*ell := by ring
    rw [he]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    change 1+(4*M)/(2*ell)+M/2≤1+(5/2:ℝ)*M
    have hdiv : (4*M)/(2*ell)≤2*M := (div_le_iff₀ (by positivity : 0<2*ell)).2
      (by nlinarith only [mul_le_mul_of_nonneg_left hell hM0.le])
    nlinarith only [hdiv]

end SqrtDiffusion.CurrentUpper
