import SqrtDiffusion.Tests.MeanDisplacementAccuracy
import SqrtDiffusion.Oracle.AnchorQueryDomination
import SqrtDiffusion.Oracle.EstimateQueryDomination
import SqrtDiffusion.Oracle.QueryLawTransfer
import SqrtDiffusion.Channel.MomentDomination

/-! # Actual two-stage mean-estimate histories

The anchor is computed from the first fresh Gaussian. Its retained law is
unnormalized and precedes the second Gaussian and current test decision.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def meanHistoryScoreError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (t : ℝ) (y : E) : E := field t y - Channel.posteriorMean prior t y

lemma measurable_meanHistoryScoreError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field)) (t : ℝ) :
    Measurable (meanHistoryScoreError prior field t) :=
  (hf.comp (measurable_const.prodMk measurable_id)).sub
    ((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id))

def meanHistoryAnchor (field : ℝ → E → E) (u a : ℝ) (x : H → E) (p : H × E) : E :=
  Oracle.anchorEstimate field u a (x p.1) p.2

lemma measurable_meanHistoryAnchor (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a : ℝ) (x : H → E) (hx : Measurable x) : Measurable (meanHistoryAnchor field u a x) := by
  unfold meanHistoryAnchor Oracle.anchorEstimate
  have hq : Measurable (fun p : H × E => (u-Real.log (Oracle.queryScale a), Oracle.anchorQuery a (x p.1) p.2)) := by
    unfold Oracle.anchorQuery
    fun_prop
  exact (hf.comp hq).const_smul (Oracle.queryScale a)

def meanHistoryAnchorGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p D κ : ℝ) (x : H → E) : Set (H × E) :=
  {q | q.2 ∈ Oracle.fineOracleException prior u a p D κ (x q.1)}

lemma measurableSet_meanHistoryAnchorGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p D κ : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (meanHistoryAnchorGaussianBad prior u a p D κ x) := by
  have hm : Measurable (fun p : H×E => Channel.posteriorMean prior u (x p.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  exact measurableSet_lt measurable_const
    ((measurable_meanHistoryAnchor (Channel.posteriorMean prior) (Oracle.measurable_posteriorMean prior) u a x hx).sub hm).norm

def meanHistoryAnchorScoreBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a δ0 : ℝ) (x : H → E) : Set (H × E) :=
  {q | δ0 < Oracle.anchorScoreError prior field u a (x q.1) q.2}

lemma measurableSet_meanHistoryAnchorScoreBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a δ0 : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (meanHistoryAnchorScoreBad prior field u a δ0 x) := by
  have hq : Measurable (fun q : H × E => Oracle.anchorQuery a (x q.1) q.2) := by
    unfold Oracle.anchorQuery
    fun_prop
  exact measurableSet_lt measurable_const
    (((measurable_meanHistoryScoreError prior field hf (u-Real.log (Oracle.queryScale a))).comp hq).norm)

def meanHistoryFirstGood (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p D κ δ0 : ℝ) (barX Δ : H → E) : Set (H × E) :=
  Oracle.anchorQueryRetention a Δ ∩
    (meanHistoryAnchorGaussianBad prior u a p D κ (fun h => barX h+Δ h))ᶜ ∩
    (meanHistoryAnchorScoreBad prior field u a δ0 (fun h => barX h+Δ h))ᶜ

lemma measurableSet_meanHistoryFirstGood (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a p D κ δ0 : ℝ) (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ) :
    MeasurableSet (meanHistoryFirstGood prior field u a p D κ δ0 barX Δ) :=
  ((Oracle.measurableSet_anchorQueryRetention a Δ hΔ).inter
    (measurableSet_meanHistoryAnchorGaussianBad prior u a p D κ _ (hb.add hΔ)).compl).inter
    (measurableSet_meanHistoryAnchorScoreBad prior field hf u a δ0 _ (hb.add hΔ)).compl

def meanHistoryFirstLaw (μ : Measure H) (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p D κ δ0 : ℝ) (barX Δ : H → E) : Measure (H × E) :=
  (μ.prod γ).restrict (meanHistoryFirstGood prior field u a p D κ δ0 barX Δ)

instance meanHistoryFirstLaw_finite (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p D κ δ0 : ℝ) (barX Δ : H → E) :
    IsFiniteMeasure (meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ) := by
  unfold meanHistoryFirstLaw
  infer_instance

/-- Restriction after the first fresh Gaussian preserves the original nominal-law coefficient. -/
theorem meanHistoryFirstLaw_nominal_domination (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p D κ δ0 Cnom : ℝ) (barX Δ : H → E) (hb : Measurable barX)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u) :
    (meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ).map (fun q => barX q.1) ≤
      ENNReal.ofReal Cnom • Channel.outputLaw prior u := by
  have hm := Measure.map_mono (Measure.restrict_le_self (μ := μ.prod γ)
    (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ)) (hb.comp measurable_fst)
  have he : (μ.prod γ).map (fun q : H × E => barX q.1) = μ.map barX := by
    change (μ.prod γ).map (barX ∘ Prod.fst) = μ.map barX
    rw [← Measure.map_map hb measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  exact (hm.trans_eq he).trans hnom

/-- First-stage raw score transfer on its genuine retained anchor query law. -/
theorem meanHistoryAnchorScoreBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a Lret cRet Cnom eps0 δ0 : ℝ)
    (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hδ0 : 0 < δ0)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hsmall : ∀ᵐ h ∂μ, ‖Δ h‖^2/a ≤ cRet/Lret)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hint : Integrable (fun y => ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) ≤ eps0) :
    ((μ.prod γ).restrict (Oracle.anchorQueryRetention a Δ))
      (meanHistoryAnchorScoreBad prior field u a δ0 (fun h => barX h+Δ h)) ≤
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0^2) := by
  have hdom := Oracle.retained_anchor_query_domination μ prior u a Lret cRet Cnom
    ha hLret hcRet hCnom barX Δ hb hΔ hsmall hnom
  have herr' : (∫⁻ y, ENNReal.ofReal (‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2)
      ∂Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) ≤ ENNReal.ofReal eps0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal herr
  exact Oracle.restricted_query_error_probability (μ.prod γ) (Oracle.anchorQueryRetention a Δ)
    (Oracle.displacedAnchorQuery a barX Δ) (Oracle.measurable_displacedAnchorQuery a barX Δ hb hΔ)
    (Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) _ _ hdom
    (meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)))
    (measurable_meanHistoryScoreError prior field hf _) δ0 hδ0 herr'

/-- The actual good anchor and raw error event derive the anchor radius on the
retained first-stage history. No anchor-accuracy conclusion is an input. -/
theorem meanHistoryFirstLaw_anchor_bound (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p c K D R κ δ0 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y))) (Channel.posterior prior u (barX h+Δ h)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y)) ∂Channel.posterior prior u (barX h+Δ h)) ≤ Real.exp K) :
    ∀ᵐ q ∂meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ,
      ‖meanHistoryAnchor field u a (fun h => barX h+Δ h) q - Channel.posteriorMean prior u (barX q.1+Δ q.1)‖ ≤ R/2 := by
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)
  have he := (hproj.ae hexp).filter_mono (ae_restrict_le (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ))
  have hm := (hproj.ae hbound).filter_mono (ae_restrict_le (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ))
  have hmem := ae_restrict_mem (μ := μ.prod γ) (measurableSet_meanHistoryFirstGood prior field hf u a p D κ δ0 barX Δ hb hΔ)
  filter_upwards [he, hm, hmem] with q heq hmq hq
  have hg0 : q.2 ∉ Oracle.fineOracleException prior u a p D κ (barX q.1+Δ q.1) := hq.1.2
  have hscore : Oracle.anchorScoreError prior field u a (barX q.1+Δ q.1) q.2 ≤ δ0 := le_of_not_gt hq.2
  exact ((Oracle.fine_prescribed_estimate_accuracy prior u a p c K D R κ δ0
    ha hp hc hK hD hκ hsmall hradius hraw (barX q.1+Δ q.1) field heq hmq).2.2 q.2 hg0 hscore).2

omit [MeasurableSpace H] in
theorem queryComparisonShift_norm_sq_le (a : ℝ) (ha : 0 < a) (Δ β m : E) (B : ℝ)
    (_hB : 0 ≤ B) (hβ : ‖β-m‖ ≤ B) :
    ‖Oracle.queryComparisonShift a Δ β m‖^2 ≤ 2*‖Δ‖^2/a+2*a*B^2 := by
  have hsum : ‖Oracle.queryComparisonShift a Δ β m‖^2 ≤
      2*‖Oracle.anchorDisplacement a Δ‖^2+2*‖Real.sqrt a • (β-m)‖^2 := by
    have hn := norm_add_le (Oracle.anchorDisplacement a Δ) (Real.sqrt a • (β-m))
    change ‖Oracle.anchorDisplacement a Δ + Real.sqrt a • (β-m)‖^2 ≤ _
    nlinarith [norm_nonneg (Oracle.anchorDisplacement a Δ + Real.sqrt a • (β-m)),
      norm_nonneg (Oracle.anchorDisplacement a Δ), norm_nonneg (Real.sqrt a • (β-m)),
      sq_nonneg (‖Oracle.anchorDisplacement a Δ‖-‖Real.sqrt a • (β-m)‖)]
  rw [Oracle.norm_sq_anchorDisplacement a ha, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt ha.le] at hsum
  have hs : ‖β-m‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
  have hmul := mul_le_mul_of_nonneg_left hs ha.le
  calc
    _ ≤ 2*(‖Δ‖^2/a)+2*(a*‖β-m‖^2) := hsum
    _ ≤ 2*(‖Δ‖^2/a)+2*(a*B^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by ring

/-- The computed anchor and the pre-draw mean-shift/numerical geometry imply
the actual likelihood-shift cap under the first-stage restricted law. -/
theorem meanHistoryFirstLaw_shift_bound (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (_hf : Measurable (Function.uncurry field)) (u a p D κ δ0 R Bshift Lret cRet : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) (hBshift : 0 ≤ Bshift)
    (barX Δ : H → E) (_hb : Measurable barX) (_hΔ : Measurable Δ)
    (hanchor : ∀ᵐ q ∂meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ,
      ‖meanHistoryAnchor field u a (fun h => barX h+Δ h) q - Channel.posteriorMean prior u (barX q.1+Δ q.1)‖ ≤ R/2)
    (hshift : ∀ᵐ h ∂μ, ‖Channel.posteriorMean prior u (barX h+Δ h) - Channel.posteriorMean prior u (barX h)‖ ≤ Bshift)
    (hnum : ∀ᵐ h ∂μ, 2*‖Δ h‖^2/a+2*a*(R/2+Bshift)^2 ≤ cRet/Lret) :
    ∀ᵐ q ∂meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ,
      ‖Oracle.estimateHistoryShift prior u a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
        (meanHistoryAnchor field u a (fun h => barX h+Δ h)) q‖^2 ≤ cRet/Lret := by
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)
  have hs := (hproj.ae hshift).filter_mono (ae_restrict_le (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ))
  have hn := (hproj.ae hnum).filter_mono (ae_restrict_le (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ))
  filter_upwards [hanchor, hs, hn] with q hβ hsq hnq
  have hnorm : ‖meanHistoryAnchor field u a (fun h => barX h+Δ h) q - Channel.posteriorMean prior u (barX q.1)‖ ≤ R/2+Bshift := by
    have htri := norm_add_le
      (meanHistoryAnchor field u a (fun h => barX h+Δ h) q - Channel.posteriorMean prior u (barX q.1+Δ q.1))
      (Channel.posteriorMean prior u (barX q.1+Δ q.1) - Channel.posteriorMean prior u (barX q.1))
    simp only [sub_add_sub_cancel] at htri
    exact htri.trans (add_le_add hβ hsq)
  exact (queryComparisonShift_norm_sq_le a ha (Δ q.1) _ _ (R/2+Bshift) (by positivity) hnorm).trans hnq

def meanHistorySecondRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ) (barX Δ : H → E) : Set ((H×E)×E) :=
  Oracle.estimateQueryRetention prior u a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
    (meanHistoryAnchor field u a (fun h => barX h+Δ h))

def meanHistoryEstimateScoreBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a δ1 : ℝ) (barX Δ : H → E) : Set ((H×E)×E) :=
  {q | δ1 < Oracle.estimateScoreError prior field u a (barX q.1.1+Δ q.1.1) q.1.2 q.2}

lemma measurableSet_meanHistorySecondRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a : ℝ) (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ) :
    MeasurableSet (meanHistorySecondRetention prior field u a barX Δ) :=
  Oracle.measurableSet_estimateQueryRetention prior u a _ _ _ (hb.comp measurable_fst)
    (hΔ.comp measurable_fst) (measurable_meanHistoryAnchor field hf u a _ (hb.add hΔ))

lemma measurableSet_meanHistoryEstimateScoreBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a δ1 : ℝ) (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ) :
    MeasurableSet (meanHistoryEstimateScoreBad prior field u a δ1 barX Δ) := by
  have hq := Oracle.measurable_displacedEstimateQuery a
    (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
    (meanHistoryAnchor field u a (fun h => barX h+Δ h)) (hb.comp measurable_fst)
    (hΔ.comp measurable_fst) (measurable_meanHistoryAnchor field hf u a _ (hb.add hΔ))
  exact measurableSet_lt measurable_const
    (((measurable_meanHistoryScoreError prior field hf (u+Real.log (Oracle.queryScale a))).comp hq).norm)

/-- The second raw-score failure is measured only on histories retained before
the second Gaussian and the actual second likelihood retention. -/
theorem meanHistoryEstimateScoreBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p D κ δ0 Lret cRet Cnom T eps1 δ1 : ℝ)
    (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T) (hδ1 : 0 < δ1)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hsmall : ∀ᵐ q ∂meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ,
      ‖Oracle.estimateHistoryShift prior u a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
        (meanHistoryAnchor field u a (fun h => barX h+Δ h)) q‖^2 ≤ cRet/Lret)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hint : Integrable (fun y => ‖meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))) ≤ eps1) :
    ((meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ).prod γ).restrict
      (meanHistorySecondRetention prior field u a barX Δ)
      (meanHistoryEstimateScoreBad prior field u a δ1 barX Δ) ≤
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)+T/2)) * ENNReal.ofReal eps1 / ENNReal.ofReal (δ1^2) := by
  let μ0 := meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ
  let β := meanHistoryAnchor field u a (fun h => barX h+Δ h)
  have hβ : Measurable β := measurable_meanHistoryAnchor field hf u a _ (hb.add hΔ)
  have htrace' := ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)).ae htrace).filter_mono
    (ae_restrict_le (s := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ))
  have hnom' := meanHistoryFirstLaw_nominal_domination μ prior field u a p D κ δ0 Cnom barX Δ hb hnom
  have hpair := Oracle.retained_estimate_pair_domination μ0 prior u a Lret cRet Cnom T
    ha hLret hcRet hCnom hT (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1) β
    (hb.comp measurable_fst) (hΔ.comp measurable_fst) hβ hsmall htrace' hnom'
  have hdom := Measure.map_mono hpair measurable_snd
  have hP : Measurable (Oracle.displacedEstimatePair a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1) β) :=
    Oracle.measurable_displacedEstimatePair a _ _ _ (hb.comp measurable_fst) (hΔ.comp measurable_fst) hβ
  rw [Measure.map_map measurable_snd hP, Measure.map_smul _ measurable_snd.aemeasurable,
    Oracle.localizationCoupling_second_marginal prior u a ha] at hdom
  have herr' : (∫⁻ y, ENNReal.ofReal (‖meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)) y‖^2)
      ∂Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))) ≤ ENNReal.ofReal eps1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal herr
  exact Oracle.restricted_query_error_probability (μ0.prod γ) _
    (Oracle.displacedEstimateQuery a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1) β)
    (Oracle.measurable_displacedEstimateQuery a _ _ _ (hb.comp measurable_fst) (hΔ.comp measurable_fst) hβ)
    (Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))) _ _ hdom
    (meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)))
    (measurable_meanHistoryScoreError prior field hf _) δ1 hδ1 herr'

theorem meanHistorySecondRetentionFailure_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p D κ δ0 Lret cRet : ℝ)
    (hLret : 0 < Lret) (hcRet : 0 < cRet)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hsmall : ∀ᵐ q ∂meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ,
      ‖Oracle.estimateHistoryShift prior u a (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
        (meanHistoryAnchor field u a (fun h => barX h+Δ h)) q‖^2 ≤ cRet/Lret) :
    ((meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ).prod γ)
      (meanHistorySecondRetention prior field u a barX Δ)ᶜ ≤
      μ univ * ENNReal.ofReal (Real.exp (-Lret/(2*cRet))) := by
  have h := Oracle.estimate_query_exception_mass
    (meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ) prior u a Lret cRet hLret hcRet
    (fun q : H×E => barX q.1) (fun q : H×E => Δ q.1)
    (meanHistoryAnchor field u a (fun h => barX h+Δ h))
    (hb.comp measurable_fst) (hΔ.comp measurable_fst)
    (measurable_meanHistoryAnchor field hf u a _ (hb.add hΔ)) hsmall
  have hm : meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ univ ≤ μ univ := by
    have hle : meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ ≤ μ.prod γ := Measure.restrict_le_self
    have he : (μ.prod γ) univ = μ univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, (measure_univ : (γ) univ = 1), mul_one]
    exact (Measure.le_iff'.mp hle univ).trans_eq he
  exact h.trans (mul_le_mul' hm le_rfl)

end SqrtDiffusion.Tests
