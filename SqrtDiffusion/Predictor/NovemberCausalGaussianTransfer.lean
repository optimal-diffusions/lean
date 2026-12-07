import SqrtDiffusion.Predictor.NovemberCausalScoreGate
import SqrtDiffusion.Predictor.NovemberCausalQueries
import SqrtDiffusion.Oracle.EstimateQueryDomination

/-! The actual fresh Gaussian transfer for one computed predictor query.
The history measure is unnormalized and already restricted by all previous
successes. The nominal-law, shift and trace conditions must be provided
by that prefix in the sampler, not by conditioning on the current draw. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

theorem nodeQueryPoint_eq_estimateQuery
    (t a : ℝ) (x cache noise : E) :
    nodeQueryPoint t a x cache noise =
      estimateQuery a x (Real.exp t • cache) noise := by
  simp [nodeQueryPoint, nodeQueryScale, estimateQuery, queryScale, smul_smul]

theorem query_shift_from_separate_margins
    (a : ℝ) (ha : 0 < a) (Δ β posteriorMean : E) :
    ‖queryComparisonShift a Δ β posteriorMean‖^2 ≤
      2*(‖Δ‖^2/a)+2*a*‖β-posteriorMean‖^2 := by
  have hS : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hI : 0 ≤ (Real.sqrt a)⁻¹ := inv_nonneg.mpr hS
  let x := (Real.sqrt a)⁻¹ • Δ
  let y := Real.sqrt a • (β-posteriorMean)
  have hnorm := norm_add_le x y
  have hp := pow_le_pow_left₀ (norm_nonneg (x+y)) hnorm 2
  have hsq : (‖x‖+‖y‖)^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have hx : ‖x‖^2 = ‖Δ‖^2/a := by
    unfold x
    rw [norm_smul, Real.norm_of_nonneg hI, mul_pow, inv_pow, Real.sq_sqrt ha.le]
    ring
  have hy : ‖y‖^2 = a*‖β-posteriorMean‖^2 := by
    unfold y
    rw [norm_smul, Real.norm_of_nonneg hS, mul_pow, Real.sq_sqrt ha.le]
  have h := hp.trans hsq
  rw [hx,hy] at h
  exact h.trans_eq (by ring)

variable {History : Type*} [MeasurableSpace History]

/-- Actual retained shifted-Gaussian measure domination transported to the
second marginal, with an explicit score threshold and retention penalty. -/
theorem causal_query_score_threshold
    (previous : Measure History) [IsFiniteMeasure previous]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a L c Cnom T : ℝ) (ha : 0 < a) (hL : 0 < L) (hc : 0 < c)
    (hC : 0 ≤ Cnom) (hT : 0 ≤ T)
    (barX Δ β : History → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hshift : ∀ᵐ h ∂previous, ‖estimateHistoryShift prior u a barX Δ β h‖^2 ≤ c/L)
    (htrace : ∀ᵐ h ∂previous,
      a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : previous.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (loss : E → ℝ≥0∞) (hl : Measurable loss)
    {cutoff ζ : ℝ≥0∞} (hc0 : cutoff ≠ 0) (hcTop : cutoff ≠ ∞)
    (herr : (∫⁻ y, loss y ∂Channel.outputLaw prior (u+Real.log (queryScale a))) ≤ ζ) :
    (previous.prod γ) {p | cutoff ≤ loss (displacedEstimateQuery a barX Δ β p)} ≤
      previous univ * ENNReal.ofReal (Real.exp (-L/(2*c))) +
        ENNReal.ofReal (Cnom*Real.exp (1+c/(2*L)+T/2)) * (ζ/cutoff) := by
  let kept := estimateQueryRetention prior u a barX Δ β
  let queried := displacedEstimateQuery a barX Δ β
  have hq : Measurable queried :=
    measurable_displacedEstimateQuery a barX Δ β hx hΔ hβ
  have hpair := retained_estimate_pair_domination previous prior u a L c Cnom T
    ha hL hc hC hT barX Δ β hx hΔ hβ hshift htrace hnom
  have hdom := Measure.map_mono hpair measurable_snd
  have hp := measurable_displacedEstimatePair a barX Δ β hx hΔ hβ
  rw [Measure.map_map measurable_snd hp, Measure.map_smul _ measurable_snd.aemeasurable,
    localizationCoupling_second_marginal prior u a ha] at hdom
  have hdiscard := estimate_query_exception_mass previous prior u a L c hL hc
    barX Δ β hx hΔ hβ hshift
  have hdom' :
      ((previous.prod γ).restrict (univ ∩ kept)).map queried ≤
        ENNReal.ofReal (Cnom * Real.exp (1+c/(2*L)+T/2)) •
          Channel.outputLaw prior (u+Real.log (queryScale a)) := by
    rw [univ_inter]
    exact hdom
  have hres := score_threshold_of_retained_query (previous.prod γ)
    (Channel.outputLaw prior (u+Real.log (queryScale a))) (univ : Set (History × E))
    kept queried loss hq hl hc0 hcTop hdom'
    (by simpa only [univ_inter] using hdiscard) herr
  simpa only [univ_inter] using hres

/-- Apply the one-node bound to a literal event in the original
history/noise product. The gate is on the preceding history only. -/
theorem causal_first_score_threshold
    (history : Measure History) [IsFiniteMeasure history] (pre : Set History)
    (hpre : MeasurableSet pre)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a L c T : ℝ) (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hT : 0 ≤ T)
    (barX Δ β : History → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hshift : ∀ᵐ h ∂history.restrict pre,
      ‖estimateHistoryShift prior u a barX Δ β h‖^2 ≤ c/L)
    (htrace : ∀ᵐ h ∂history.restrict pre,
      a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : history.map barX ≤ Channel.outputLaw prior u)
    (loss : E → ℝ≥0∞) (hl : Measurable loss)
    {cutoff ζ : ℝ≥0∞} (hc0 : cutoff ≠ 0) (hcTop : cutoff ≠ ∞)
    (herr : (∫⁻ y, loss y ∂Channel.outputLaw prior (u+Real.log (queryScale a))) ≤ ζ) :
    (history.prod γ) ((Prod.fst ⁻¹' pre) ∩
        {p | cutoff ≤ loss (displacedEstimateQuery a barX Δ β p)}) ≤
      history pre * ENNReal.ofReal (Real.exp (-L/(2*c))) +
        ENNReal.ofReal (Real.exp (1+c/(2*L)+T/2)) * (ζ/cutoff) := by
  have hnom' : (history.restrict pre).map barX ≤
      ENNReal.ofReal 1 • Channel.outputLaw prior u := by
    rw [ENNReal.ofReal_one, one_smul]
    exact (Measure.map_mono Measure.restrict_le_self hx).trans hnom
  have hbound := causal_query_score_threshold (history.restrict pre) prior u a L c 1 T
    ha hL hc zero_le_one hT barX Δ β hx hΔ hβ hshift htrace hnom' loss hl hc0 hcTop herr
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply'
    (hpre.prod MeasurableSet.univ), Measure.restrict_apply_univ, one_mul] at hbound
  have hprod : pre ×ˢ (univ : Set E) = Prod.fst ⁻¹' pre := by
    ext; simp
  rwa [hprod, inter_comm] at hbound

set_option maxHeartbeats 1000000 in
/-- Conditional localization error for the second, fresh Gaussian draw,
integrated on the actual preceding-success law. The source posterior
exponential moment and anchor bounds are needed only almost everywhere
under that unnormalized history law. -/
theorem causal_query_localization_tail
    (previous : Measure History) [IsFiniteMeasure previous]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c₁ K R κ B : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁)
    (hK1 : 1 ≤ K) (hR : 0 ≤ R) (hsmall : a*p*R^2 ≤ 1/4)
    (hcut : 8*K/c₁ ≤ R^2) (hκ : 1 < κ)
    (x β : History → E) (hx : Measurable x) (hβ : Measurable β)
    (hGood : ∀ᵐ h ∂previous,
      ‖β h-Channel.posteriorMean prior u (x h)‖ ≤ R ∧
      Integrable (fun y => Real.exp (c₁*‖Channel.posteriorFluctuation prior u (x h) y‖^2))
        (Channel.posterior prior u (x h)) ∧
      (∫ y, Real.exp (c₁*‖Channel.posteriorFluctuation prior u (x h) y‖^2)
        ∂Channel.posterior prior u (x h)) ≤ Real.exp K ∧
      likelihoodErrorScale prior u a p c₁ R (x h) ≤ B) :
    (previous.prod γ) {h | κ*B <
      ‖exactEstimateAtAnchor prior u a (x h.1) (β h.1) h.2 -
        Channel.posteriorMean prior u (x h.1)‖} ≤
      previous univ * ENNReal.ofReal κ ^ (-p) := by
  let g := fun h : History × E =>
    exactEstimateAtAnchor prior u a (x h.1) (β h.1) h.2 -
      Channel.posteriorMean prior u (x h.1)
  have hquery : Measurable (fun h : History × E =>
      estimateQuery a (x h.1) (β h.1) h.2) := by
    unfold estimateQuery
    have hx' : Measurable (fun h : History × E => x h.1) := hx.comp measurable_fst
    have hb' : Measurable (fun h : History × E => β h.1) := hβ.comp measurable_fst
    have hg' : Measurable (Prod.snd : History × E → E) := measurable_snd
    have hA : Measurable (fun _ : History × E => a) := measurable_const
    have hI : Measurable (fun _ : History × E => (queryScale a)⁻¹) := measurable_const
    have hS : Measurable (fun _ : History × E => Real.sqrt a) := measurable_const
    exact hI.smul ((hx'.add (hA.smul hb')).add (hS.smul hg'))
  have harg : Measurable (fun h : History × E =>
      (u+Real.log (queryScale a), estimateQuery a (x h.1) (β h.1) h.2)) :=
    measurable_const.prodMk hquery
  have hm : Measurable (fun h : History × E => Channel.posteriorMean prior u (x h.1)) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  have hI : Measurable (fun _ : History × E => (queryScale a)⁻¹) := measurable_const
  have hg : Measurable g := (hI.smul ((measurable_posteriorMean prior).comp harg)).sub hm
  have hbad : MeasurableSet {h | κ*B < ‖g h‖} :=
    measurableSet_lt measurable_const hg.norm
  change (previous.prod γ) {h | κ*B < ‖g h‖} ≤ _
  rw [Measure.prod_apply hbad]
  calc
    _ ≤ ∫⁻ _ : History, ENNReal.ofReal κ ^ (-p) ∂previous := by
      apply lintegral_mono_ae
      filter_upwards [hGood] with h hh
      obtain ⟨hβh,hexp,hbudget,hscale⟩ := hh
      have hNorm := (exactEstimateAtAnchor_memLp_bound prior u a p c₁ K R ha hp hc hK1 hR
        hsmall hcut (x h) (β h) hβh hexp hbudget).2
      have hBound := real_order_norm_tail γ
        (fun noise => exactEstimateAtAnchor prior u a (x h) (β h) noise -
          Channel.posteriorMean prior u (x h)) p (likelihoodErrorScale prior u a p c₁ R (x h)) κ
        (by linarith) (likelihoodErrorScale_pos prior u a p c₁ R (x h) ha hp hc)
        (by linarith) hNorm
      apply (measure_mono ?_).trans hBound
      intro noise hnoise
      exact (mul_le_mul_of_nonneg_left hscale (by linarith)).trans_lt hnoise
    _ = _ := by rw [lintegral_const, mul_comm]

end SqrtDiffusion.Predictor.NovemberCausal
