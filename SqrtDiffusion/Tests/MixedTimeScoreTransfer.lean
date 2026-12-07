import SqrtDiffusion.Tests.MixedTimeScoreAlgebra
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy
import SqrtDiffusion.Oracle.BridgeDomination
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Actual mixed-time statistic error on retained histories

This is a conditional consumer of actual per-pair joint domination, not a
claim that uninstantiated algorithm histories already satisfy that premise.
All integrals and failure measures retain the original unnormalized measure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι

def mixedTimeHistoryScale (v : ℝ) (j : Bool) : ℝ := if j then v else 1

def mixedTimeHistoryDirection (g : Ω → E × E) (j sign : Bool) (ω : Ω) : E :=
  if sign then (if j then (g ω).2 else (g ω).1) else -(if j then (g ω).2 else (g ω).1)

def mixedTimeHistoryNominal (z cache : Ω → E) (v : ℝ) (j : Bool) (ω : Ω) : E :=
  cachedEulerPoint (z ω) (cache ω) (mixedTimeHistoryScale v j)

def mixedTimeHistoryQuery (z cache : Ω → E) (g : Ω → E × E) (v a : ℝ)
    (j sign : Bool) (ω : Ω) : E :=
  mixedTimeQuery (z ω) (cache ω) (mixedTimeHistoryScale v j) a (mixedTimeHistoryDirection g j sign ω)

def mixedTimeHistoryDisplacement (z cache : Ω → E) (barX : Bool → Ω → E)
    (v : ℝ) (j : Bool) (ω : Ω) : E :=
  mixedTimeHistoryNominal z cache v j ω - barX j ω

def mixedTimeHistoryScoreError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (j : Bool) (x : E) : E :=
  field (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) x -
    Channel.posteriorMean prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) x

def mixedTimeHistoryProjection (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (z cache : Ω → E) (g : Ω → E × E)
    (j sign : Bool) (ω : Ω) : ℝ :=
  mixedTimeScoreProjection prior field s (z ω) (cache ω) (mixedTimeHistoryScale v j) a
    (mixedTimeHistoryDirection g j sign ω)

def mixedTimeHistoryStatisticError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (z cache : Ω → E) (g : Ω → E × E) (ω : Ω) : ℝ :=
  approximateMixedTimeStatistic field s (z ω) (cache ω) v a (g ω) -
    exactMixedTimeStatistic prior s (z ω) (cache ω) v a (g ω)

lemma mixedTimeHistoryScale_pos (v : ℝ) (hv : 0 < v) (j : Bool) :
    0 < mixedTimeHistoryScale v j := by cases j <;> simp [mixedTimeHistoryScale, hv]

lemma measurable_mixedTimeHistoryDirection (g : Ω → E × E) (hg : Measurable g) (j sign : Bool) :
    Measurable (mixedTimeHistoryDirection g j sign) := by
  cases j <;> cases sign <;> unfold mixedTimeHistoryDirection <;> dsimp <;> fun_prop

lemma measurable_mixedTimeHistoryNominal (z cache : Ω → E) (hz : Measurable z) (hc : Measurable cache)
    (v : ℝ) (j : Bool) : Measurable (mixedTimeHistoryNominal z cache v j) := by
  unfold mixedTimeHistoryNominal cachedEulerPoint
  fun_prop

lemma measurable_mixedTimeHistoryQuery (z cache : Ω → E) (g : Ω → E × E)
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g) (v a : ℝ) (j sign : Bool) :
    Measurable (mixedTimeHistoryQuery z cache g v a j sign) := by
  have hn := measurable_mixedTimeHistoryNominal z cache hz hc v j
  have hd := measurable_mixedTimeHistoryDirection g hg j sign
  unfold mixedTimeHistoryQuery mixedTimeQuery
  exact ((hn.const_smul (mixedTimeHistoryScale v j)).add (hc.const_smul a) |>.add
    (hd.const_smul (Real.sqrt a))).const_smul (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)⁻¹

/-- Each actual signed score projection is controlled using its own joint-law premise. -/
theorem mixedTimeHistoryProjection_integrable_bound (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure Ω) (s v a Cdom Bδ ε : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (z cache : Ω → E) (g : Ω → E × E) (barX : Bool → Ω → E)
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g)
    (hb : ∀ j, Measurable (barX j)) (j sign : Bool)
    (he : Measurable (mixedTimeHistoryScoreError prior field s v a j))
    (hL2 : MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
    (herror : ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2)
    (hdom : μ.map (fun ω => (barX j ω, mixedTimeHistoryQuery z cache g v a j sign ω)) ≤
      ENNReal.ofReal Cdom • Oracle.localizationCoupling prior (s + Real.log (mixedTimeHistoryScale v j))
        (a / mixedTimeHistoryScale v j ^ 2))
    (hmargin : ∀ᵐ ω ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
      (mixedTimeHistoryDisplacement z cache barX v j) ω‖ ^ 2 ≤ Bδ) :
    Integrable (fun ω => mixedTimeHistoryProjection prior field s v a z cache g j sign ω ^ 2) μ ∧
      ∫ ω, mixedTimeHistoryProjection prior field s v a z cache g j sign ω ^ 2 ∂μ ≤
        2 * Cdom * (1 + Bδ) * ε ^ 2 := by
  let w := mixedTimeHistoryScale v j
  let Q := mixedTimeHistoryQuery z cache g v a j sign
  let Δ := mixedTimeHistoryDisplacement z cache barX v j
  let e := mixedTimeHistoryScoreError prior field s v a j
  have hw : 0 < w := mixedTimeHistoryScale_pos v hv j
  have hQ := measurable_mixedTimeHistoryQuery z cache g hz hc hg v a j sign
  have hΔ : Measurable Δ := (measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j)
  have ht := mixedTimeQuery_time s hw ha
  have hL2' : MemLp e 2 (Channel.outputLaw prior ((s + Real.log w) + Real.log (Oracle.queryScale (a / w ^ 2)))) := by
    rw [← ht]
    exact hL2
  have herror' : (∫ x, ‖e x‖ ^ 2
      ∂Channel.outputLaw prior ((s + Real.log w) + Real.log (Oracle.queryScale (a / w ^ 2)))) ≤ ε ^ 2 := by
    rw [← ht]
    exact herror
  have hbound := Oracle.shiftedBridgeProjection_sq_integrable_bound prior μ (s + Real.log w)
    (a / w ^ 2) Cdom Bδ ε (div_pos ha (sq_pos_of_pos hw)) hC hB
    (barX j) Q Δ (hb j) hQ hΔ e he hdom hmargin hL2' herror'
  have heq : Oracle.shiftedBridgeProjection (a / w ^ 2) (barX j) Q Δ e =
      mixedTimeHistoryProjection prior field s v a z cache g j sign := by
    funext ω
    unfold Oracle.shiftedBridgeProjection
    rw [Oracle.shiftedLocalizationBridge_scaled_source w a hw ha]
    have hn : barX j ω + Δ ω = cachedEulerPoint (z ω) (cache ω) w := by
      dsimp [Δ, mixedTimeHistoryDisplacement, mixedTimeHistoryNominal, w]
      module
    rw [hn]
    rfl
  simpa only [heq] using hbound

/-- Actual statistic assembly: no bound on a projection or statistic is assumed. -/
theorem mixedTimeHistoryStatisticError_integrable_bound (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure Ω) (s v a Cdom Bδ ε : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (z cache : Ω → E) (g : Ω → E × E) (barX : Bool → Ω → E)
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g)
    (hb : ∀ j, Measurable (barX j))
    (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j))
    (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
    (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2)
    (hdom : ∀ j sign, μ.map (fun ω => (barX j ω, mixedTimeHistoryQuery z cache g v a j sign ω)) ≤
      ENNReal.ofReal Cdom • Oracle.localizationCoupling prior (s + Real.log (mixedTimeHistoryScale v j))
        (a / mixedTimeHistoryScale v j ^ 2))
    (hmargin : ∀ j, ∀ᵐ ω ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
      (mixedTimeHistoryDisplacement z cache barX v j) ω‖ ^ 2 ≤ Bδ) :
    Integrable (fun ω => mixedTimeHistoryStatisticError prior field s v a z cache g ω ^ 2) μ ∧
      ∫ ω, mixedTimeHistoryStatisticError prior field s v a z cache g ω ^ 2 ∂μ ≤
        8 * Cdom * (1 + Bδ) * (v - 1) ^ 2 * ε ^ 2 / a := by
  let P := mixedTimeHistoryProjection prior field s v a z cache g
  let F := mixedTimeHistoryStatisticError prior field s v a z cache g
  have hP (j sign : Bool) := mixedTimeHistoryProjection_integrable_bound prior field μ s v a Cdom Bδ ε
    hv ha hC hB z cache g barX hz hc hg hb j sign (he j) (hL2 j) (herror j) (hdom j sign) (hmargin j)
  have hPm (j sign : Bool) : Measurable (P j sign) := by
    have hq := measurable_mixedTimeHistoryQuery z cache g hz hc hg v a j sign
    have hd := measurable_mixedTimeHistoryDirection g hg j sign
    have hn := measurable_mixedTimeHistoryNominal z cache hz hc v j
    have hbridge : Measurable (fun ω => mixedTimeBridge (z ω) (cache ω)
        (mixedTimeHistoryScale v j) a (mixedTimeHistoryDirection g j sign ω)) := by
      unfold mixedTimeBridge
      exact ((hn.const_smul (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)).sub
        (hq.const_smul (mixedTimeHistoryScale v j))).const_smul (Real.sqrt a)⁻¹
    exact continuous_inner.measurable.comp (hbridge.prodMk ((he j).comp hq))
  have heq (ω : Ω) : F ω = (v - 1) / (2 * Real.sqrt a) *
      (P true true ω + P true false ω - P false true ω - P false false ω) := by
    exact approximateMixedTimeStatistic_sub_exact prior field s (z ω) (cache ω) v a (g ω) ha
  have hFm : Measurable F := by
    have hm := (((hPm true true).add (hPm true false)).sub (hPm false true)).sub (hPm false false)
    have hh := hm.const_smul ((v - 1) / (2 * Real.sqrt a))
    convert hh using 1
    funext ω
    exact heq ω
  let S := fun ω => P true true ω ^ 2 + P true false ω ^ 2 + P false true ω ^ 2 + P false false ω ^ 2
  have hiS : Integrable S μ := (((hP true true).1.add (hP true false).1).add (hP false true).1).add (hP false false).1
  have hpoint (ω : Ω) : F ω ^ 2 ≤ (v - 1) ^ 2 / a * S ω :=
    approximateMixedTimeStatistic_error_sq_le prior field s (z ω) (cache ω) v a (g ω) ha
  have hiF : Integrable (fun ω => F ω ^ 2) μ := (hiS.const_mul ((v - 1) ^ 2 / a)).mono_nonneg
    (hFm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hpoint)
  refine ⟨hiF, ?_⟩
  apply (integral_mono hiF (hiS.const_mul ((v - 1) ^ 2 / a)) hpoint).trans
  rw [integral_const_mul]
  have hSum : (∫ ω, S ω ∂μ) ≤ 8 * Cdom * (1 + Bδ) * ε ^ 2 := by
    unfold S
    rw [integral_add (f := fun ω => P true true ω ^ 2 + P true false ω ^ 2 + P false true ω ^ 2)
      (g := fun ω => P false false ω ^ 2)
      (((hP true true).1.add (hP true false).1).add (hP false true).1) (hP false false).1,
      integral_add (f := fun ω => P true true ω ^ 2 + P true false ω ^ 2)
      (g := fun ω => P false true ω ^ 2) ((hP true true).1.add (hP true false).1) (hP false true).1,
      integral_add (hP true true).1 (hP true false).1]
    linarith [(hP true true).2, (hP true false).2, (hP false true).2, (hP false false).2]
  apply (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq
  ring

/-- Retained Markov bound at the source threshold, with no division by history mass. -/
theorem mixedTimeHistoryStatisticError_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure Ω) (s v a Cdom Bδ ε : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (z cache : Ω → E) (g : Ω → E × E) (barX : Bool → Ω → E)
    (hz : Measurable z) (hc : Measurable cache) (hg : Measurable g)
    (hb : ∀ j, Measurable (barX j))
    (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j))
    (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
    (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2)
    (hdom : ∀ j sign, μ.map (fun ω => (barX j ω, mixedTimeHistoryQuery z cache g v a j sign ω)) ≤
      ENNReal.ofReal Cdom • Oracle.localizationCoupling prior (s + Real.log (mixedTimeHistoryScale v j))
        (a / mixedTimeHistoryScale v j ^ 2))
    (hmargin : ∀ j, ∀ᵐ ω ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
      (mixedTimeHistoryDisplacement z cache barX v j) ω‖ ^ 2 ≤ Bδ)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL : 0 < L2) :
    μ {ω | θ / L2 < |mixedTimeHistoryStatisticError prior field s v a z cache g ω|} ≤
      ENNReal.ofReal (8 * Cdom * (1 + Bδ) * (v - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  obtain ⟨hi, hbound⟩ := mixedTimeHistoryStatisticError_integrable_bound prior field μ s v a Cdom Bδ ε
    hv ha hC hB z cache g barX hz hc hg hb he hL2 herror hdom hmargin
  let F := mixedTimeHistoryStatisticError prior field s v a z cache g
  have ht : 0 < θ / L2 := div_pos hθ hL
  have ht₂ : 0 < (θ / L2) ^ 2 := sq_pos_of_pos ht
  have hmarkov := meas_ge_le_lintegral_div (μ := μ)
    (hi.1.aemeasurable.ennreal_ofReal) (ENNReal.ofReal_pos.mpr ht₂).ne' ENNReal.ofReal_ne_top
  have hsubset : {ω | θ / L2 < |F ω|} ⊆
      {ω | ENNReal.ofReal ((θ / L2) ^ 2) ≤ ENNReal.ofReal (F ω ^ 2)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le hω.le 2
  apply ((measure_mono hsubset).trans hmarkov).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) (le_refl (ENNReal.ofReal ((θ / L2) ^ 2))⁻¹)).trans_eq
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos ht₂]
  congr 1
  field_simp

/-- The source look-ahead scale reduces the statistic coefficient to `288 h²`. -/
theorem mixedTimeScoreBudget_exp_le (h a Cdom Bδ ε : ℝ) (hh : 0 ≤ h)
    (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ) :
    8 * Cdom * (1 + Bδ) * (Real.exp (3 * h) - 1) ^ 2 * ε ^ 2 / a ≤
      288 * Cdom * (1 + Bδ) * h ^ 2 * ε ^ 2 / a := by
  have hsq := (exp_three_mul_scale_bounds h hh hupper).2.2.2.1
  have hmul := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 8 * Cdom * (1 + Bδ) * ε ^ 2 / a by positivity)
  convert hmul using 1 <;> ring

end SqrtDiffusion.Tests
