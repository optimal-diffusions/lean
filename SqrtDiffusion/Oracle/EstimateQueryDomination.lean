import SqrtDiffusion.Oracle.GaussianQueryComparison
import SqrtDiffusion.Oracle.GaussianQueryLaw
import SqrtDiffusion.Oracle.RandomAnchor

/-! # Actual retained estimate-query pair domination

The actual nominal point is kept in the pair. Only the pre-draw nominal-law
domination and a.e. likelihood-shift/trace margins enter the history theorem.
Retained history mass is never normalized.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

omit [MeasurableSpace H] in
private def inverseEstimateNoise (a : ℝ) (x y z : E) : E :=
  (Real.sqrt a)⁻¹ • (queryScale a • z - x - a • y)

omit [Fintype ι] [MeasurableSpace H] in
private theorem inverseEstimateNoise_query (a : ℝ) (ha : 0 < a) (x y g : E) :
    inverseEstimateNoise a x y (estimateQuery a x y g) = g := by
  unfold inverseEstimateNoise estimateQuery
  rw [smul_smul, mul_inv_cancel₀ (queryScale_pos ha).ne', one_smul]
  have he : x + a • y + Real.sqrt a • g - x - a • y = Real.sqrt a • g := by abel
  rw [he, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]

omit [Fintype ι] [MeasurableSpace H] in
private theorem query_inverseEstimateNoise (a : ℝ) (ha : 0 < a) (x y z : E) :
    estimateQuery a x y (inverseEstimateNoise a x y z) = z := by
  unfold estimateQuery inverseEstimateNoise
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]
  have he : x + a • y + (queryScale a • z - x - a • y) = queryScale a • z := by abel
  rw [he, smul_smul, inv_mul_cancel₀ (queryScale_pos ha).ne', one_smul]

omit [MeasurableSpace H] in
/-- Genuine fixed-history restricted Gaussian law versus the actual posterior-mixture kernel. -/
theorem retained_estimate_fixed_law_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u a L c traceBudget : ℝ) (ha : 0 < a) (x Δ β : E)
    (hsmall : ‖queryComparisonShift a Δ β (Channel.posteriorMean prior u x)‖ ^ 2 ≤ c / L)
    (htrace : a * Matrix.trace (Posterior.channelCovarianceMatrix prior u x) ≤ traceBudget) :
    ((γ).restrict {g | ⟪g, queryComparisonShift a Δ β (Channel.posteriorMean prior u x)⟫ ≤ 1}).map
      (fun g => estimateQuery a (x + Δ) β g) ≤
      ENNReal.ofReal (Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        localizationKernel prior u a x := by
  let yStar := β + a⁻¹ • Δ
  let ζ := queryComparisonShift a Δ β (Channel.posteriorMean prior u x)
  let Q : E → E := fun g => estimateQuery a x yStar g
  let S : Set E := {z | ⟪inverseEstimateNoise a x yStar z, ζ⟫ ≤ 1}
  have hQ : Measurable Q := by unfold Q estimateQuery; fun_prop
  have hS : MeasurableSet S := by unfold S inverseEstimateNoise; measurability
  have hpre : Q ⁻¹' S = {g | ⟪g, ζ⟫ ≤ 1} := by
    ext g
    simp only [Set.mem_preimage, S, Q, Set.mem_ofPred_eq, inverseEstimateNoise_query a ha]
  have hQeq : (fun g => estimateQuery a (x + Δ) β g) = Q :=
    funext (fun g => estimateQuery_displaced_nominal a ha x Δ β g)
  rw [hQeq, ← hpre, ← Measure.restrict_map hQ hS]
  change ((γ).map (fun g => estimateQuery a x yStar g)).restrict S ≤ _
  have hK : Measurable (fun z => ENNReal.ofReal (localizationDensity prior u a x z)) :=
    ((measurable_localizationDensity prior u a).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [query_gaussian_eq_withDensity a ha, restrict_withDensity hS,
    ← withDensity_indicator hS, localizationKernel_eq_withDensity prior u a ha,
    ← withDensity_smul _ hK]
  apply withDensity_mono
  filter_upwards [] with z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    let g := inverseEstimateNoise a x yStar z
    have hcompare := displaced_queryGaussianDensity_le_localizationDensity prior u a ha x Δ β g
    rw [estimateQuery_displaced_nominal a ha, query_inverseEstimateNoise a ha] at hcompare
    have hexp : ⟪g, ζ⟫ + ‖ζ‖ ^ 2 / 2 +
        a / 2 * Matrix.trace (Posterior.channelCovarianceMatrix prior u x) ≤
        1 + c / (2 * L) + traceBudget / 2 := by
      have hg : ⟪g, ζ⟫ ≤ 1 := hz
      have hcdiv : c / (2 * L) = (c / L) / 2 := by ring
      rw [hcdiv]
      dsimp [ζ] at *
      linarith
    have hbound := hcompare.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hexp) (localizationDensity_pos prior u a ha x z).le)
    change ENNReal.ofReal (queryGaussianDensity a x yStar z) ≤
      ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (localizationDensity prior u a x z)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hbound
  · rw [Set.indicator_of_notMem hz]
    exact zero_le

def estimateHistoryShift (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (barX Δ β : H → E) (h : H) : E :=
  queryComparisonShift a (Δ h) (β h) (Channel.posteriorMean prior u (barX h))

def estimateQueryRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (barX Δ β : H → E) : Set (H × E) :=
  {p | ⟪p.2, estimateHistoryShift prior u a barX Δ β p.1⟫ ≤ 1}

def displacedEstimateQuery (a : ℝ) (barX Δ β : H → E) (p : H × E) : E :=
  estimateQuery a (barX p.1 + Δ p.1) (β p.1) p.2

def displacedEstimatePair (a : ℝ) (barX Δ β : H → E) (p : H × E) : E × E :=
  (barX p.1, displacedEstimateQuery a barX Δ β p)

lemma measurable_estimateHistoryShift (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ)
    (hβ : Measurable β) : Measurable (estimateHistoryShift prior u a barX Δ β) := by
  have hm : Measurable (fun h => Channel.posteriorMean prior u (barX h)) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk hx)
  unfold estimateHistoryShift queryComparisonShift
  exact (hΔ.const_smul (Real.sqrt a)⁻¹).add ((hβ.sub hm).const_smul (Real.sqrt a))

lemma measurableSet_estimateQueryRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ)
    (hβ : Measurable β) : MeasurableSet (estimateQueryRetention prior u a barX Δ β) := by
  have hz := measurable_estimateHistoryShift prior u a barX Δ β hx hΔ hβ
  unfold estimateQueryRetention
  exact measurableSet_le (continuous_inner.measurable.comp (measurable_snd.prodMk (hz.comp measurable_fst))) measurable_const

lemma measurable_displacedEstimateQuery (a : ℝ) (barX Δ β : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β) :
    Measurable (displacedEstimateQuery a barX Δ β) := by
  unfold displacedEstimateQuery estimateQuery
  fun_prop

lemma measurable_displacedEstimatePair (a : ℝ) (barX Δ β : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β) :
    Measurable (displacedEstimatePair a barX Δ β) :=
  (hx.comp measurable_fst).prodMk (measurable_displacedEstimateQuery a barX Δ β hx hΔ hβ)

theorem estimate_query_exception_mass (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a L c : ℝ) (hL : 0 < L) (hc : 0 < c)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ᵐ h ∂μ, ‖estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ c / L) :
    (μ.prod γ) (estimateQueryRetention prior u a barX Δ β)ᶜ ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  rw [Measure.prod_apply (measurableSet_estimateQueryRetention prior u a barX Δ β hx hΔ hβ).compl]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (Real.exp (-L / (2 * c))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsmall] with h hh
      simpa [estimateQueryRetention, Set.compl_ofPred, not_le] using
        gaussian_translation_exception_bound (estimateHistoryShift prior u a barX Δ β h) L c hL hc hh
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- Actual retained joint query law, derived from a pre-draw nominal-law bound. -/
theorem retained_estimate_pair_domination (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a L c C0 traceBudget : ℝ)
    (ha : 0 < a) (_hL : 0 < L) (_hc : 0 < c) (hC0 : 0 ≤ C0) (_hT : 0 ≤ traceBudget)
    (barX Δ β : H → E) (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ᵐ h ∂μ, ‖estimateHistoryShift prior u a barX Δ β h‖ ^ 2 ≤ c / L)
    (htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ traceBudget)
    (hnom : μ.map barX ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u) :
    ((μ.prod γ).restrict (estimateQueryRetention prior u a barX Δ β)).map
      (displacedEstimatePair a barX Δ β) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        localizationCoupling prior u a := by
  let mult := ENNReal.ofReal (Real.exp (1 + c / (2 * L) + traceBudget / 2))
  have hP := measurable_displacedEstimatePair a barX Δ β hx hΔ hβ
  have hA := measurableSet_estimateQueryRetention prior u a barX Δ β hx hΔ hβ
  apply Measure.le_iff.mpr
  intro B hB
  let k : E → ℝ≥0∞ := fun x => localizationKernel prior u a x (Prod.mk x ⁻¹' B)
  have hk : Measurable k := Kernel.measurable_kernel_prodMk_left hB
  have hsection : (∫⁻ h, (γ) {g | displacedEstimatePair a barX Δ β (h, g) ∈ B ∧
      (h, g) ∈ estimateQueryRetention prior u a barX Δ β} ∂μ) ≤ mult * ∫⁻ h, k (barX h) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hsmall, htrace] with h hh ht
    have hs := Measure.le_iff.mp (retained_estimate_fixed_law_le prior u a L c traceBudget ha
      (barX h) (Δ h) (β h) hh ht) (Prod.mk (barX h) ⁻¹' B) (hB.preimage measurable_prodMk_left)
    rw [Measure.map_apply (by unfold estimateQuery; fun_prop) (hB.preimage measurable_prodMk_left),
      Measure.restrict_apply ((hB.preimage measurable_prodMk_left).preimage (by unfold estimateQuery; fun_prop)),
      Measure.smul_apply] at hs
    simpa [displacedEstimatePair, displacedEstimateQuery, estimateQueryRetention,
      estimateHistoryShift, k, mult, Set.preimage, Set.inter_def] using hs
  have hnomInt : (∫⁻ h, k (barX h) ∂μ) ≤ ENNReal.ofReal C0 *
      ∫⁻ x, k x ∂Channel.outputLaw prior u := by
    rw [← lintegral_map hk hx, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hnom le_rfl
  rw [Measure.map_apply hP hB, Measure.restrict_apply (hB.preimage hP),
    Measure.prod_apply ((hB.preimage hP).inter hA), Measure.smul_apply]
  have hcomp : localizationCoupling prior u a B = ∫⁻ x, k x ∂Channel.outputLaw prior u := by
    rw [← outputLaw_compProd_localizationKernel prior u a, Measure.compProd_apply hB]
  rw [hcomp]
  apply hsection.trans
  apply (mul_le_mul' le_rfl hnomInt).trans_eq
  dsimp [mult]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul hC0]

end SqrtDiffusion.Oracle
