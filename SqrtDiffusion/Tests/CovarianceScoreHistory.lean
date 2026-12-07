import SqrtDiffusion.Tests.CovarianceTest
import SqrtDiffusion.Oracle.EstimateQueryDomination
import SqrtDiffusion.Oracle.QueryLawTransfer

/-! # Actual covariance returned-score errors on finite reached histories

The query law is derived from pre-draw nominal domination and likelihood
margins. History mass is not normalized. Each independent Gaussian coordinate
has the same actual history-dependent point and computed anchor.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def covarianceHistoryScoreError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ) (y : E) : E :=
  field (u + Real.log (Oracle.queryScale a)) y -
    Channel.posteriorMean prior (u + Real.log (Oracle.queryScale a)) y

def covarianceRawErrorThreshold (a cCov L : ℝ) : ℝ :=
  Oracle.queryScale a * cCov * Real.sqrt a * L

def covarianceQueryDominationCoefficient (Cnom Lret cRet T : ℝ) : ℝ :=
  Cnom * Real.exp (1 + cRet / (2 * Lret) + T / 2)

def covarianceSingleQueryErrorBudget (μ : Measure H) (a cCov L Lret cRet Cnom T eps2 : ℝ) : ℝ≥0∞ :=
  μ univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
    ENNReal.ofReal (covarianceQueryDominationCoefficient Cnom Lret cRet T) * ENNReal.ofReal eps2 /
      ENNReal.ofReal (covarianceRawErrorThreshold a cCov L ^ 2)

def covarianceHistorySingleReturnedBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (barX Δ β : H → E) : Set (H × E) :=
  {p | cCov * Real.sqrt a * L <
    ‖covarianceProbeEstimate field u a (barX p.1 + Δ p.1) (β p.1) p.2 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a (barX p.1 + Δ p.1) (β p.1) p.2‖}

theorem measurable_covarianceHistoryScoreError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a)))) :
    Measurable (covarianceHistoryScoreError prior field u a) :=
  hf.sub ((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id))

/-- Actual retained query domination, projected from the proved localization pair. -/
theorem covarianceRetainedQuery_domination (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a Lret cRet Cnom T : ℝ)
    (ha : 0 < a) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u) :
    Oracle.restrictedQueryLaw (μ.prod γ) (Oracle.estimateQueryRetention prior u a barX Δ β)
      (Oracle.displacedEstimateQuery a barX Δ β) ≤
      ENNReal.ofReal (covarianceQueryDominationCoefficient Cnom Lret cRet T) •
        Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  have hp := Oracle.retained_estimate_pair_domination μ prior u a Lret cRet Cnom T
    ha hLret hcRet hCnom hT barX Δ β hx hΔ hβ hsmall htrace hnom
  have hm := Measure.map_mono hp measurable_snd
  rw [Measure.map_map measurable_snd (Oracle.measurable_displacedEstimatePair a barX Δ β hx hΔ hβ),
    Measure.map_smul _ measurable_snd.aemeasurable, Oracle.localizationCoupling_second_marginal prior u a ha] at hm
  exact hm

theorem covarianceHistorySingleReturnedBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a cCov L Lret cRet Cnom T eps2 : ℝ)
    (ha : 0 < a) (hcCov : 0 < cCov) (hL : 1 ≤ L)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ᵐ h ∂μ, ‖Oracle.estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ cRet / Lret)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a))))
    (hint : Integrable (fun y => ‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
      (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))))
    (herr : (∫ y, ‖covarianceHistoryScoreError prior field u a y‖ ^ 2
      ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps2) :
    (μ.prod γ) (covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β) ≤
      covarianceSingleQueryErrorBudget μ a cCov L Lret cRet Cnom T eps2 := by
  let A := Oracle.estimateQueryRetention prior u a barX Δ β
  let q := covarianceRawErrorThreshold a cCov L
  let bad := {p : H × E | q < ‖covarianceHistoryScoreError prior field u a
    (Oracle.displacedEstimateQuery a barX Δ β p)‖}
  have hq : 0 < q := by
    dsimp [q, covarianceRawErrorThreshold]
    exact mul_pos (mul_pos (mul_pos (Oracle.queryScale_pos ha) hcCov) (Real.sqrt_pos.mpr ha)) (by linarith)
  have hA := Oracle.measurableSet_estimateQueryRetention prior u a barX Δ β hx hΔ hβ
  have hdom := covarianceRetainedQuery_domination μ prior u a Lret cRet Cnom T
    ha hLret hcRet hCnom hT barX Δ β hx hΔ hβ hsmall htrace hnom
  have herror : (∫⁻ y, ENNReal.ofReal (‖covarianceHistoryScoreError prior field u a y‖ ^ 2)
      ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ ENNReal.ofReal eps2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal herr
  have hret := Oracle.restricted_query_error_probability (μ.prod γ) A
    (Oracle.displacedEstimateQuery a barX Δ β) (Oracle.measurable_displacedEstimateQuery a barX Δ β hx hΔ hβ)
    (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)))
    (ENNReal.ofReal (covarianceQueryDominationCoefficient Cnom Lret cRet T)) (ENNReal.ofReal eps2)
    hdom (covarianceHistoryScoreError prior field u a) (measurable_covarianceHistoryScoreError prior field u a hf)
    q hq herror
  have hexc := Oracle.estimate_query_exception_mass μ prior u a Lret cRet hLret hcRet
    barX Δ β hx hΔ hβ hsmall
  have heq : covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β = bad := by
    ext p
    dsimp [covarianceHistorySingleReturnedBad, bad]
    rw [covarianceProbeEstimate_score_error prior field u a ha]
    change cCov * Real.sqrt a * L < (Oracle.queryScale a)⁻¹ * ‖covarianceHistoryScoreError prior field u a
      (Oracle.displacedEstimateQuery a barX Δ β p)‖ ↔ q < _
    rw [inv_mul_eq_div, lt_div_iff₀ (Oracle.queryScale_pos ha)]
    dsimp [q, covarianceRawErrorThreshold]
    ring_nf
  rw [heq]
  have hsub : bad ⊆ Aᶜ ∪ (bad ∩ A) := by
    intro p hp
    by_cases hpA : p ∈ A
    · exact Or.inr ⟨hp, hpA⟩
    · exact Or.inl hpA
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  rw [← Measure.restrict_apply' hA]
  exact add_le_add hexc hret

lemma measurable_covarianceHistoryProbeEstimate (field : ℝ → E → E) (u a : ℝ)
    (x β g : H → E) (hx : Measurable x) (hβ : Measurable β) (hg : Measurable g)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a)))) :
    Measurable (fun h => covarianceProbeEstimate field u a (x h) (β h) (g h)) := by
  have hq : Measurable (fun h => Oracle.estimateQuery a (x h) (β h) (g h)) := by
    unfold Oracle.estimateQuery
    fun_prop
  exact (hf.comp hq).const_smul ((Oracle.queryScale a)⁻¹)

lemma measurableSet_covarianceHistorySingleReturnedBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (barX Δ β : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a)))) :
    MeasurableSet (covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β) := by
  have hpoint : Measurable (fun p : H × E => barX p.1 + Δ p.1) := (hx.comp measurable_fst).add (hΔ.comp measurable_fst)
  have hanchor : Measurable (fun p : H × E => β p.1) := hβ.comp measurable_fst
  have hscore := measurable_covarianceHistoryProbeEstimate field u a _ _ _ hpoint hanchor measurable_snd hf
  have hmean := measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u a _ _ _
    hpoint hanchor measurable_snd
    ((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id))
  exact measurableSet_lt measurable_const (hscore.sub hmean).norm

/-- The selected actual Gaussian of either sign keeps the original finite history law. -/
theorem measurePreserving_covarianceHistoryCoordinate (μ : Measure H) [IsFiniteMeasure μ]
    (J : ℕ) (i : Fin J) (sign : Bool) :
    MeasurePreserving (fun p : H × (Fin J → E × E) =>
      (p.1, if sign then (p.2 i).1 else (p.2 i).2))
      (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) (μ.prod γ) := by
  have hi := measurePreserving_eval (fun _ : Fin J => (γ).prod γ) i
  have hs : MeasurePreserving (fun g : E × E => if sign then g.1 else g.2) ((γ).prod γ) γ := by
    cases sign
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  exact (MeasurePreserving.id μ).prod (hs.comp hi)

/-- Union of exactly two returned-estimate errors for each actual pair. -/
theorem covarianceHistoryReturnedBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a cCov L : ℝ) (barX Δ β : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hf : Measurable (field (u + Real.log (Oracle.queryScale a)))) (J : ℕ) (budget : ℝ≥0∞)
    (hsingle : (μ.prod γ) (covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β) ≤ budget) :
    (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ)))
      {p | ¬ covarianceReturnedErrorBounds prior field u a cCov L (barX p.1 + Δ p.1) (β p.1) J p.2} ≤
      2 * (J : ℝ≥0∞) * budget := by
  let bad := covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β
  let sel := fun (i : Fin J) (sign : Bool) (p : H × (Fin J → E × E)) =>
    (p.1, if sign then (p.2 i).1 else (p.2 i).2)
  have hm := measurableSet_covarianceHistorySingleReturnedBad prior field u a cCov L barX Δ β hx hΔ hβ hf
  have hcoord (i : Fin J) (sign : Bool) :
      (μ.prod (Measure.pi (fun _ : Fin J => (γ).prod γ))) ((sel i sign) ⁻¹' bad) ≤ budget := by
    have hp := measurePreserving_covarianceHistoryCoordinate (ι := ι) μ J i sign
    rw [← hp.map_eq, Measure.map_apply hp.measurable hm] at hsingle
    exact hsingle
  have hsub : {p | ¬ covarianceReturnedErrorBounds prior field u a cCov L (barX p.1 + Δ p.1) (β p.1) J p.2} ⊆
      ⋃ i : Fin J, ⋃ sign : Bool, (sel i sign) ⁻¹' bad := by
    intro p hp
    simp only [covarianceReturnedErrorBounds, not_forall, not_and, not_le] at hp
    obtain ⟨i, hi⟩ := hp
    apply mem_iUnion.mpr ⟨i, ?_⟩
    by_cases hfirst : cCov * Real.sqrt a * L < ‖covarianceProbeEstimate field u a (barX p.1 + Δ p.1) (β p.1) (p.2 i).1 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a (barX p.1 + Δ p.1) (β p.1) (p.2 i).1‖
    · exact mem_iUnion.mpr ⟨true, hfirst⟩
    · exact mem_iUnion.mpr ⟨false, hi (le_of_not_gt hfirst)⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ i : Fin J, ∑ sign : Bool, budget := by
      exact Finset.sum_le_sum (fun i _ => (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun sign _ => hcoord i sign)))
    _ = _ := by simp; ring

end SqrtDiffusion.Tests
