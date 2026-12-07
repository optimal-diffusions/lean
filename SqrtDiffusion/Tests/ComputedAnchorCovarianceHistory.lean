import SqrtDiffusion.Tests.FineEstimateHistory
import SqrtDiffusion.Tests.CovarianceDecisionHistory

/-! # Actual covariance tests including the freshly computed anchor

The original law draws one anchor Gaussian, then one independent array of J
pairs. All later probes use that same actual anchor. Its accuracy and later
likelihood cap are derived on the genuine first-stage restricted history.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
local notation "γPairs" J => Measure.pi (fun _ : Fin J => Measure.prod (stdGaussian E) (stdGaussian E))

/-- Only original posterior, score, pre-draw geometry and numerical inputs. -/
structure ComputedAnchorCovarianceConditions (μ : Measure H) (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (J : ℕ) (barX Δ : H → E) : Prop where
  hfield : Measurable (Function.uncurry field)
  hbarX : Measurable barX
  hΔ : Measurable Δ
  ha : 0 < a
  hp : 2 ≤ p
  hc : 0 < c
  hrate : 0 ≤ rate
  hD : 1 ≤ D
  hK1 : 1 ≤ K
  hKD : K ≤ C₀ * D
  hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
    (Channel.posteriorFluctuation prior u (barX h + Δ h) y))) (Channel.posterior prior u (barX h + Δ h))
  hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
    (Channel.posteriorFluctuation prior u (barX h + Δ h) y)) ∂Channel.posterior prior u (barX h + Δ h)) ≤ Real.exp K
  hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)
  hB : 0 ≤ B
  hfloor : Real.exp (-B * p) ≤ a
  hJ : 0 < J
  hL : 1 ≤ L
  hcCov : 0 < cCov
  hTest : 0 < κTest
  hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8
  hE : covarianceTestAdditiveError p rate cCov L ≤ κTest * L / 4
  hDanchor : 2 * K / c ≤ D
  hAnchor : 1 < κAnchor
  hsmall : a * p * D ≤ 1 / 32
  hRanchor : 0 ≤ Ranchor
  hradius : κAnchor * Oracle.anchorErrorScale a p D ≤ Ranchor / 4
  hraw : Oracle.queryScale a * δ0 ≤ Ranchor / 4
  hδ0 : 0 < δ0
  hcovRadius : Ranchor / 2 ≤ Real.sqrt (Posterior.conditioningCoarseRadiusSq
    (Posterior.conditioningRadiusCoefficient c C₀ rate) D p)
  hLret : 0 < Lret
  hcRet : 0 < cRet
  hCnom : 0 ≤ Cnom
  hT : 0 ≤ T
  hBshift : 0 ≤ Bshift
  hanchorShift : ∀ᵐ h ∂μ, ‖Δ h‖ ^ 2 / a ≤ cRet / Lret
  htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T
  hshift : ∀ᵐ h ∂μ, ‖Channel.posteriorMean prior u (barX h + Δ h) - Channel.posteriorMean prior u (barX h)‖ ≤ Bshift
  hnum : ∀ᵐ h ∂μ, 2 * ‖Δ h‖ ^ 2 / a + 2 * a * (Ranchor / 2 + Bshift) ^ 2 ≤ cRet / Lret
  hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u
  hint0 : Integrable (fun y => ‖meanHistoryScoreError prior field (u - Real.log (Oracle.queryScale a)) y‖ ^ 2)
    (Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)))
  heps0 : 0 ≤ eps0
  herr0 : (∫ y, ‖meanHistoryScoreError prior field (u - Real.log (Oracle.queryScale a)) y‖ ^ 2
    ∂Channel.outputLaw prior (u - Real.log (Oracle.queryScale a))) ≤ eps0
  hint1 : Integrable (fun y => ‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
    (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)))
  heps1 : 0 ≤ eps1
  herr1 : (∫ y, ‖covarianceHistoryScoreError prior field u a y‖ ^ 2
    ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps1

def computedAnchorCovarianceStatistic (field : ℝ → E → E) (u a : ℝ)
    (barX Δ : H → E) (J : ℕ) (q : (H × E) × (Fin J → E × E)) : ℝ :=
  covarianceEstimateStatistic field u a (barX q.1.1 + Δ q.1.1)
    (meanHistoryAnchor field u a (fun h => barX h + Δ h) q.1) J q.2

def computedAnchorCovarianceTarget (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (barX Δ : H → E) (J : ℕ) (q : (H × E) × (Fin J → E × E)) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (barX q.1.1 + Δ q.1.1)))

def computedAnchorCovarianceErrorBudget (μ : Measure H)
    (a p cCov L κAnchor δ0 Lret cRet Cnom T eps0 eps1 : ℝ) (J : ℕ) : ℝ≥0∞ :=
  μ univ * (ENNReal.ofReal κAnchor) ^ (-p) +
    μ univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
    ENNReal.ofReal (Cnom * Real.exp (1 + cRet / (2 * Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0 ^ 2) +
    μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
    2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps1

lemma measurable_computedAnchorCovarianceStatistic (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a : ℝ) (barX Δ : H → E)
    (hb : Measurable barX) (hΔ : Measurable Δ) (J : ℕ) :
    Measurable (computedAnchorCovarianceStatistic field u a barX Δ J) := by
  have hx : Measurable (fun q : (H × E) × (Fin J → E × E) => barX q.1.1 + Δ q.1.1) :=
    (hb.comp measurable_fst.fst).add (hΔ.comp measurable_fst.fst)
  have hβ := (measurable_meanHistoryAnchor field hf u a (fun h => barX h + Δ h) (hb.add hΔ)).comp
    (measurable_fst : Measurable (Prod.fst : (H × E) × (Fin J → E × E) → H × E))
  have hfplus : Measurable (field (u + Real.log (Oracle.queryScale a))) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hg (i : Fin J) : Measurable (fun q : (H × E) × (Fin J → E × E) => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hp (i : Fin J) := measurable_covarianceHistoryProbeEstimate field u a _ _ _ hx hβ (hg i).fst hfplus
  have hn (i : Fin J) := measurable_covarianceHistoryProbeEstimate field u a _ _ _ hx hβ (hg i).snd hfplus
  have hpair (i : Fin J) : Measurable (fun q : (H × E) × (Fin J → E × E) =>
      pairedCovarianceProbe field u a (barX q.1.1 + Δ q.1.1)
        (meanHistoryAnchor field u a (fun h => barX h + Δ h) q.1) (q.2 i)) :=
    ((hp i).sub (hn i)).const_smul ((Real.sqrt (2 * a))⁻¹)
  unfold computedAnchorCovarianceStatistic covarianceEstimateStatistic rootMeanSquare
  exact ((Finset.measurable_sum _ (fun i _ => (hpair i).norm.pow_const 2)).const_mul _).sqrt

lemma measurable_computedAnchorCovarianceTarget (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ) (J : ℕ) :
    Measurable (computedAnchorCovarianceTarget prior u barX Δ J) :=
  (measurable_covarianceHistoryFrobeniusSq prior u _
    ((hb.comp measurable_fst.fst).add (hΔ.comp measurable_fst.fst))).sqrt

lemma measurableSet_computedAnchorCovarianceFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field)) (u a κ L : ℝ)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ) (J : ℕ) :
    MeasurableSet (falseDecision (computedAnchorCovarianceStatistic field u a barX Δ J)
      (computedAnchorCovarianceTarget prior u barX Δ J) κ L (κ / 4) (3 * κ)) :=
  measurableSet_falseDecision (measurable_computedAnchorCovarianceStatistic field hf u a barX Δ hb hΔ J)
    (measurable_computedAnchorCovarianceTarget prior u barX Δ hb hΔ J) κ L (κ / 4) (3 * κ)

/-- Three original first-stage failures, before the fresh covariance array. -/
theorem computedAnchorCovariance_firstFailure_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (J : ℕ) (barX Δ : H → E)
    (data : ComputedAnchorCovarianceConditions μ prior field u a p c K C₀ rate D B cCov κTest L
      Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 J barX Δ) :
    (μ.prod γ) (meanHistoryFirstGood prior field u a p D κAnchor δ0 barX Δ)ᶜ ≤
      μ univ * (ENNReal.ofReal κAnchor) ^ (-p) + μ univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
      ENNReal.ofReal (Cnom * Real.exp (1 + cRet / (2 * Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0 ^ 2) := by
  let A := Oracle.anchorQueryRetention a Δ
  let G := meanHistoryAnchorGaussianBad prior u a p D κAnchor (fun h => barX h + Δ h)
  let S := meanHistoryAnchorScoreBad prior field u a δ0 (fun h => barX h + Δ h)
  have hA := Oracle.measurableSet_anchorQueryRetention a Δ data.hΔ
  have hG := fineHistoryGaussianBad_probability_le μ prior field u a p c K D Ranchor κAnchor δ0
    data.ha data.hp data.hc data.hK1 data.hDanchor data.hAnchor data.hsmall data.hradius data.hraw
    (fun h => barX h + Δ h) (data.hbarX.add data.hΔ) data.hexp data.hbound
  have hret := Oracle.anchor_query_exception_mass μ a Lret cRet data.ha data.hLret data.hcRet
    Δ data.hΔ data.hanchorShift
  have hscore := meanHistoryAnchorScoreBad_probability_le μ prior field data.hfield u a Lret cRet Cnom eps0 δ0
    data.ha data.hLret data.hcRet data.hCnom data.hδ0 barX Δ data.hbarX data.hΔ data.hanchorShift data.hnom data.hint0 data.herr0
  rw [Measure.restrict_apply' hA] at hscore
  have hsub : (meanHistoryFirstGood prior field u a p D κAnchor δ0 barX Δ)ᶜ ⊆ G ∪ (Aᶜ ∪ (S ∩ A)) := by
    intro q hq
    by_cases hg : q ∈ G
    · exact Or.inl hg
    right
    by_cases ha' : q ∈ A
    · right
      have hs : q ∈ S := by
        by_contra hsn
        exact hq ⟨⟨ha', hg⟩, hsn⟩
      exact ⟨hs, ha'⟩
    · exact Or.inl ha'
  apply ((measure_mono hsub).trans (measure_union_le G (Aᶜ ∪ (S ∩ A)))).trans
  have htotal := add_le_add hG ((measure_union_le Aᶜ (S ∩ A)).trans (add_le_add hret hscore))
  simpa only [add_assoc] using htotal

/-- Full original draw-order covariance probability, including the single actual anchor evaluation. -/
theorem computedAnchorCovariance_falseDecision_probability_le [DecidableEq ι]
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (J : ℕ) (barX Δ : H → E)
    (data : ComputedAnchorCovarianceConditions μ prior field u a p c K C₀ rate D B cCov κTest L
      Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 J barX Δ) :
    ((μ.prod γ).prod (γPairs J)) (falseDecision
      (computedAnchorCovarianceStatistic field u a barX Δ J) (computedAnchorCovarianceTarget prior u barX Δ J)
      κTest L (κTest / 4) (3 * κTest)) ≤
      computedAnchorCovarianceErrorBudget μ a p cCov L κAnchor δ0 Lret cRet Cnom T eps0 eps1 J := by
  let μ0 := meanHistoryFirstLaw μ prior field u a p D κAnchor δ0 barX Δ
  let A0 := meanHistoryFirstGood prior field u a p D κAnchor δ0 barX Δ
  let β := meanHistoryAnchor field u a (fun h => barX h + Δ h)
  let F := falseDecision (computedAnchorCovarianceStatistic field u a barX Δ J)
    (computedAnchorCovarianceTarget prior u barX Δ J) κTest L (κTest / 4) (3 * κTest)
  have hF : MeasurableSet F := measurableSet_computedAnchorCovarianceFalseDecision prior field data.hfield
    u a κTest L barX Δ data.hbarX data.hΔ J
  have hA0 : MeasurableSet A0 := measurableSet_meanHistoryFirstGood prior field data.hfield
    u a p D κAnchor δ0 barX Δ data.hbarX data.hΔ
  have hanchor := meanHistoryFirstLaw_anchor_bound μ prior field data.hfield u a p c K D Ranchor κAnchor δ0
    data.ha data.hp data.hc data.hK1 data.hDanchor data.hAnchor data.hsmall data.hradius data.hraw
    barX Δ data.hbarX data.hΔ data.hexp data.hbound
  have hcap := meanHistoryFirstLaw_shift_bound μ prior field data.hfield u a p D κAnchor δ0 Ranchor Bshift Lret cRet
    data.ha data.hRanchor data.hBshift barX Δ data.hbarX data.hΔ hanchor data.hshift data.hnum
  have hanchorCov : ∀ᵐ q ∂μ0, ‖β q - Channel.posteriorMean prior u (barX q.1 + Δ q.1)‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p) := by
    filter_upwards [hanchor] with q hq
    exact hq.trans data.hcovRadius
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)
  have hexp := (hproj.ae data.hexp).filter_mono (ae_restrict_le (s := A0))
  have hbound := (hproj.ae data.hbound).filter_mono (ae_restrict_le (s := A0))
  have htrace := (hproj.ae data.htrace).filter_mono (ae_restrict_le (s := A0))
  have hnom := meanHistoryFirstLaw_nominal_domination μ prior field u a p D κAnchor δ0 Cnom barX Δ data.hbarX data.hnom
  have hconditional := covarianceHistory_falseDecision_probability_le μ0 prior field
    u a p c K C₀ rate D B cCov κTest L Lret cRet Cnom T eps1
    (fun q : H × E => barX q.1) (fun q : H × E => Δ q.1) β
    (data.hbarX.comp measurable_fst) (data.hΔ.comp measurable_fst)
    (measurable_meanHistoryAnchor field data.hfield u a _ (data.hbarX.add data.hΔ))
    data.ha data.hp data.hc data.hrate data.hD data.hK1 data.hKD hexp hbound data.hprec data.hB data.hfloor hanchorCov
    J data.hJ data.hL data.hcCov data.hTest data.hθ data.hE data.hLret data.hcRet data.hCnom data.hT
    hcap htrace hnom (data.hfield.comp (measurable_const.prodMk measurable_id)) data.hint1 data.heps1 data.herr1
  have hmass : μ0 univ ≤ μ univ := by
    have hle : μ0 ≤ μ.prod γ := Measure.restrict_le_self
    have he : (μ.prod γ) univ = μ univ := by
      rw [← univ_prod_univ, Measure.prod_prod, (measure_univ : (γ) univ = 1), mul_one]
    exact (Measure.le_iff'.mp hle univ).trans_eq he
  have hbudget : covarianceSingleQueryErrorBudget μ0 a cCov L Lret cRet Cnom T eps1 ≤
      covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps1 := by
    exact add_le_add (mul_le_mul' hmass le_rfl) le_rfl
  have hconditional' : (μ0.prod (γPairs J)) F ≤
      μ univ * ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) +
      2 * (J : ℝ≥0∞) * covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps1 :=
    hconditional.trans (add_le_add (mul_le_mul' hmass le_rfl) (mul_le_mul' le_rfl hbudget))
  have hfirst := computedAnchorCovariance_firstFailure_probability_le μ prior field
    u a p c K C₀ rate D B cCov κTest L Ranchor κAnchor δ0 Lret cRet Cnom T Bshift eps0 eps1 J barX Δ data
  have hfirst' : ((μ.prod γ).prod (γPairs J)) (A0ᶜ ×ˢ univ) ≤
      μ univ * (ENNReal.ofReal κAnchor) ^ (-p) + μ univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
      ENNReal.ofReal (Cnom * Real.exp (1 + cRet / (2 * Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0 ^ 2) := by
    simpa only [Measure.prod_prod, (measure_univ : (γPairs J) univ = 1), mul_one] using hfirst
  have hrestricted : (μ0.prod (γPairs J)) F = ((μ.prod γ).prod (γPairs J)) (F ∩ (A0 ×ˢ univ)) := by
    dsimp only [μ0]
    rw [meanHistoryFirstLaw, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hF]
  have hsub : F ⊆ (A0ᶜ ×ˢ univ) ∪ (F ∩ (A0 ×ˢ univ)) := by
    intro q hq
    by_cases ha' : q.1 ∈ A0
    · exact Or.inr ⟨hq, ha', mem_univ _⟩
    · exact Or.inl ⟨ha', mem_univ _⟩
  have htotal := ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add hfirst' (hrestricted ▸ hconditional'))
  exact htotal.trans_eq (by dsimp [computedAnchorCovarianceErrorBudget]; ring)

end SqrtDiffusion.Tests
