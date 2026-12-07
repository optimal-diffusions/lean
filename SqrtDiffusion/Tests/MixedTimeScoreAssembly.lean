import SqrtDiffusion.Tests.MixedTimeQueryDomination

/-! # Actual fresh-query mixed-time score error

The four joint-law bounds are derived from pre-draw nominal and likelihood
margins. The unrestricted event splits off the actual discarded history mass.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def mixedTimeFreshStatisticError (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a : ℝ) (z cache : H → E) (p : H × (E × E)) : ℝ :=
  mixedTimeHistoryStatisticError prior field s v a (z ∘ Prod.fst) (cache ∘ Prod.fst) Prod.snd p

lemma mixedTimeBridgeMargin_lift (μ : Measure H) [IsFiniteMeasure μ] (a v Bδ : ℝ)
    (z cache : H → E) (barX : Bool → H → E) (A : Set (H × (E × E))) (j : Bool)
    (hmargin : ∀ᵐ h ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
      (mixedTimeHistoryDisplacement z cache barX v j) h‖ ^ 2 ≤ Bδ) :
    ∀ᵐ p ∂(μ.prod ((γ).prod γ)).restrict A,
      ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
        (mixedTimeHistoryDisplacement (z ∘ Prod.fst) (cache ∘ Prod.fst)
          (fun k => barX k ∘ Prod.fst) v j) p‖ ^ 2 ≤ Bδ := by
  exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (γ).prod γ)).ae hmargin).filter_mono ae_restrict_le

/-- Actual statistic integrability and retained score-error bound with no pair-law premise. -/
theorem mixedTimeFreshStatisticError_integrable_bound
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s v a L c C0 traceBudget Bδ ε : ℝ)
  (hv : 0 < v) (ha : 0 < a) (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L)
  (htrace : ∀ j, ∀ᵐ h ∂μ, (a / mixedTimeHistoryScale v j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale v j)) (barX j h)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale v j)))
  (hmargin : ∀ j, ∀ᵐ h ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX v j) h‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2) :
    Integrable (fun p => mixedTimeFreshStatisticError prior field s v a z cache p ^ 2)
      ((μ.prod ((γ).prod γ)).restrict (mixedTimeCommonRetention prior s v a z cache barX)) ∧
      (∫ p, mixedTimeFreshStatisticError prior field s v a z cache p ^ 2
        ∂(μ.prod ((γ).prod γ)).restrict (mixedTimeCommonRetention prior s v a z cache barX)) ≤
      8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) * (v - 1) ^ 2 * ε ^ 2 / a := by
  have hdom (j sign : Bool) := mixedTimeCommonPair_domination μ prior s v a L c C0 traceBudget
    hv ha hL hc0 hC hT z cache barX hz hc hb hsmall htrace hnom j sign
  exact mixedTimeHistoryStatisticError_integrable_bound prior field _ s v a _ Bδ ε
    hv ha (mul_nonneg hC (Real.exp_pos _).le) hB (z ∘ Prod.fst) (cache ∘ Prod.fst) Prod.snd
    (fun j => barX j ∘ Prod.fst) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd
    (fun j => (hb j).comp measurable_fst) he hL2 herror hdom
    (fun j => mixedTimeBridgeMargin_lift μ a v Bδ z cache barX _ j (hmargin j))

/-- Actual retained score-statistic tail; common joint domination is proved internally. -/
theorem mixedTimeFreshStatisticError_retained_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s v a L c C0 traceBudget Bδ ε : ℝ)
  (hv : 0 < v) (ha : 0 < a) (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L)
  (htrace : ∀ j, ∀ᵐ h ∂μ, (a / mixedTimeHistoryScale v j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale v j)) (barX j h)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale v j)))
  (hmargin : ∀ j, ∀ᵐ h ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX v j) h‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2) :
    ((μ.prod ((γ).prod γ)).restrict (mixedTimeCommonRetention prior s v a z cache barX))
      {p | θ / L2 < |mixedTimeFreshStatisticError prior field s v a z cache p|} ≤
      ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * (v - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  have hdom (j sign : Bool) := mixedTimeCommonPair_domination μ prior s v a L c C0 traceBudget
    hv ha hL hc0 hC hT z cache barX hz hc hb hsmall htrace hnom j sign
  exact mixedTimeHistoryStatisticError_probability_le prior field _ s v a _ Bδ ε
    hv ha (mul_nonneg hC (Real.exp_pos _).le) hB (z ∘ Prod.fst) (cache ∘ Prod.fst) Prod.snd
    (fun j => barX j ∘ Prod.fst) (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd
    (fun j => (hb j).comp measurable_fst) he hL2 herror hdom
    (fun j => mixedTimeBridgeMargin_lift μ a v Bδ z cache barX _ j (hmargin j)) θ L2 hθ hL2pos

/-- The unrestricted event adds its actual discarded mass, without conditioning. -/
theorem mixedTimeFreshStatisticError_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s v a L c C0 traceBudget Bδ ε : ℝ)
  (hv : 0 < v) (ha : 0 < a) (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L)
  (htrace : ∀ j, ∀ᵐ h ∂μ, (a / mixedTimeHistoryScale v j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale v j)) (barX j h)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale v j)))
  (hmargin : ∀ j, ∀ᵐ h ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale v j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX v j) h‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s v a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s v a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s v a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale v j) a)) ≤ ε ^ 2)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2) :
    (μ.prod ((γ).prod γ)) {p | θ / L2 < |mixedTimeFreshStatisticError prior field s v a z cache p|} ≤
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) +
      ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * (v - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  let A := mixedTimeCommonRetention prior s v a z cache barX
  let bad := {p | θ / L2 < |mixedTimeFreshStatisticError prior field s v a z cache p|}
  have hA := measurableSet_mixedTimeCommonRetention prior s v a z cache barX hz hc hb
  have hret := mixedTimeFreshStatisticError_retained_probability_le μ prior field s v a L c C0 traceBudget Bδ ε
    hv ha hL hc0 hC hT hB z cache barX hz hc hb hsmall htrace hnom hmargin he hL2 herror θ L2 hθ hL2pos
  have hexc := mixedTimeCommonRetention_exception_mass μ prior s v a L c hL hc0 z cache barX hz hc hb hsmall
  have hsub : bad ⊆ Aᶜ ∪ (bad ∩ A) := by
    intro p hp
    by_cases ha' : p ∈ A
    · exact Or.inr ⟨hp, ha'⟩
    · exact Or.inl ha'
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  rw [← Measure.restrict_apply' hA]
  exact add_le_add hexc hret

/-- Actual source small-step score-statistic probability, including discarded mass. -/
theorem mixedTimeFreshStatisticError_exp_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
  (field : ℝ → E → E) (s h a L c C0 traceBudget Bδ ε : ℝ)
  (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (ha : 0 < a) (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0)
  (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
  (z cache : H → E) (barX : Bool → H → E)
  (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
  (hsmall : ∀ j, ∀ᵐ history ∂μ, ‖mixedTimePreShift prior s (Real.exp (3 * h)) a z cache barX j history‖ ^ 2 ≤ c / L)
  (htrace : ∀ j, ∀ᵐ history ∂μ, (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2) *
    Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)) (barX j history)) ≤ traceBudget)
  (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale (Real.exp (3 * h)) j)))
  (hmargin : ∀ j, ∀ᵐ history ∂μ, ‖Oracle.bridgeDisplacement (a / mixedTimeHistoryScale (Real.exp (3 * h)) j ^ 2)
    (mixedTimeHistoryDisplacement z cache barX (Real.exp (3 * h)) j) history‖ ^ 2 ≤ Bδ)
  (he : ∀ j, Measurable (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j))
  (hL2 : ∀ j, MemLp (mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j) 2
    (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a))))
  (herror : ∀ j, ∫ x, ‖mixedTimeHistoryScoreError prior field s (Real.exp (3 * h)) a j x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (mixedTimeHistoryScale (Real.exp (3 * h)) j) a)) ≤ ε ^ 2)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2pos : 0 < L2) :
    (μ.prod ((γ).prod γ)) {p | θ / L2 < |mixedTimeFreshStatisticError prior field s (Real.exp (3 * h)) a z cache p|} ≤
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) +
      ENNReal.ofReal (288 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * h ^ 2 * ε ^ 2 * L2 ^ 2 / (a * θ ^ 2)) := by
  have hgen := mixedTimeFreshStatisticError_probability_le μ prior field s (Real.exp (3 * h)) a L c C0 traceBudget Bδ ε
    (Real.exp_pos _) ha hL hc0 hC hT hB z cache barX hz hc hb hsmall htrace hnom hmargin he hL2 herror θ L2 hθ hL2pos
  apply hgen.trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hbudget := mixedTimeScoreBudget_exp_le h a (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) Bδ ε
    hh hupper ha (mul_nonneg hC (Real.exp_pos _).le) hB
  have hmul := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ L2 ^ 2 / θ ^ 2 by positivity)
  convert hmul using 1 <;> ring

end SqrtDiffusion.Tests
