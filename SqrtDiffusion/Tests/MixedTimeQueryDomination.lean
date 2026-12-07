import SqrtDiffusion.Tests.MixedTimeScoreTransfer
import SqrtDiffusion.Oracle.EstimateQueryDomination

/-! # Actual four signed fresh queries on a common retained history law

Pair domination is derived from pre-draw nominal domination. The two fresh
Gaussian coordinates and all signs keep the same stored cache and query maps.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def mixedTimeFreshDirection (j sign : Bool) (g : E × E) : E :=
  if sign then (if j then g.2 else g.1) else -(if j then g.2 else g.1)

theorem measurePreserving_mixedTimeFreshDirection (j sign : Bool) :
    MeasurePreserving (mixedTimeFreshDirection (ι := ι) j sign) ((γ).prod γ) γ := by
  have hsel : MeasurePreserving (fun g : E × E => if j then g.2 else g.1) ((γ).prod γ) γ := by
    cases j
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  cases sign
  · exact Posterior.measurePreserving_neg_stdGaussian.comp hsel
  · exact hsel

def mixedTimeFreshHistoryMap (j sign : Bool) : H × (E × E) → H × E :=
  Prod.map id (mixedTimeFreshDirection j sign)

theorem mixedTimeFreshHistoryMap_law (μ : Measure H) [SFinite μ] (j sign : Bool) :
    (μ.prod ((γ).prod γ)).map (mixedTimeFreshHistoryMap (ι := ι) j sign) = μ.prod γ :=
  ((MeasurePreserving.id μ).prod (measurePreserving_mixedTimeFreshDirection j sign)).map_eq

def mixedTimePreShift (prior : Measure E) [IsProbabilityMeasure prior] (s v a : ℝ)
    (z cache : H → E) (barX : Bool → H → E) (j : Bool) : H → E :=
  Oracle.estimateHistoryShift prior (s + Real.log (mixedTimeHistoryScale v j))
    (a / mixedTimeHistoryScale v j ^ 2) (barX j)
    (mixedTimeHistoryDisplacement z cache barX v j) (fun h => mixedTimeHistoryScale v j • cache h)

def mixedTimeSignedRetention (prior : Measure E) [IsProbabilityMeasure prior] (s v a : ℝ)
    (z cache : H → E) (barX : Bool → H → E) (j sign : Bool) : Set (H × (E × E)) :=
  {p | ⟪mixedTimeFreshDirection j sign p.2, mixedTimePreShift prior s v a z cache barX j p.1⟫ ≤ 1}

def mixedTimeCommonRetention (prior : Measure E) [IsProbabilityMeasure prior] (s v a : ℝ)
    (z cache : H → E) (barX : Bool → H → E) : Set (H × (E × E)) :=
  mixedTimeSignedRetention prior s v a z cache barX true true ∩
    mixedTimeSignedRetention prior s v a z cache barX true false ∩
    mixedTimeSignedRetention prior s v a z cache barX false true ∩
    mixedTimeSignedRetention prior s v a z cache barX false false

def mixedTimeFreshPair (v a : ℝ) (z cache : H → E) (barX : Bool → H → E)
    (j sign : Bool) (p : H × (E × E)) : E × E :=
  (barX j p.1, mixedTimeQuery (z p.1) (cache p.1) (mixedTimeHistoryScale v j) a
    (mixedTimeFreshDirection j sign p.2))

lemma measurable_mixedTimePreShift (prior : Measure E) [IsProbabilityMeasure prior] (s v a : ℝ)
    (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j)) (j : Bool) :
    Measurable (mixedTimePreShift prior s v a z cache barX j) :=
  Oracle.measurable_estimateHistoryShift prior _ _ _ _ _ (hb j)
    ((measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j)) (hc.const_smul (mixedTimeHistoryScale v j))

lemma measurableSet_mixedTimeSignedRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z)
    (hc : Measurable cache) (hb : ∀ j, Measurable (barX j)) (j sign : Bool) :
    MeasurableSet (mixedTimeSignedRetention prior s v a z cache barX j sign) := by
  have hdir : Measurable (fun p : H × (E × E) => mixedTimeFreshDirection j sign p.2) := (measurePreserving_mixedTimeFreshDirection (ι := ι) j sign).measurable.comp measurable_snd
  have hshift : Measurable (fun p : H × (E × E) => mixedTimePreShift prior s v a z cache barX j p.1) := (measurable_mixedTimePreShift prior s v a z cache barX hz hc hb j).comp measurable_fst
  exact measurableSet_le (continuous_inner.measurable.comp (hdir.prodMk hshift)) measurable_const

lemma measurableSet_mixedTimeCommonRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z)
    (hc : Measurable cache) (hb : ∀ j, Measurable (barX j)) :
    MeasurableSet (mixedTimeCommonRetention prior s v a z cache barX) :=
  (((measurableSet_mixedTimeSignedRetention prior s v a z cache barX hz hc hb true true).inter
    (measurableSet_mixedTimeSignedRetention prior s v a z cache barX hz hc hb true false)).inter
    (measurableSet_mixedTimeSignedRetention prior s v a z cache barX hz hc hb false true)).inter
    (measurableSet_mixedTimeSignedRetention prior s v a z cache barX hz hc hb false false)

omit [MeasurableSpace H] in
lemma mixedTimeCommonRetention_subset_signed (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (z cache : H → E) (barX : Bool → H → E) (j sign : Bool) :
    mixedTimeCommonRetention prior s v a z cache barX ⊆ mixedTimeSignedRetention prior s v a z cache barX j sign := by
  intro p hp
  cases j <;> cases sign
  · exact hp.2
  · exact hp.1.2
  · exact hp.1.1.2
  · exact hp.1.1.1

/-- Each signed pair has the actual O03 law before intersecting all four events. -/
theorem mixedTimeSignedPair_law (μ : Measure H) [SFinite μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (hv : 0 < v) (ha : 0 < a) (z cache : H → E) (barX : Bool → H → E)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j)) (j sign : Bool) :
    ((μ.prod ((γ).prod γ)).restrict (mixedTimeSignedRetention prior s v a z cache barX j sign)).map
      (mixedTimeFreshPair v a z cache barX j sign) =
    ((μ.prod γ).restrict (Oracle.estimateQueryRetention prior (s + Real.log (mixedTimeHistoryScale v j))
      (a / mixedTimeHistoryScale v j ^ 2) (barX j) (mixedTimeHistoryDisplacement z cache barX v j)
      (fun h => mixedTimeHistoryScale v j • cache h))).map
      (Oracle.displacedEstimatePair (a / mixedTimeHistoryScale v j ^ 2) (barX j)
        (mixedTimeHistoryDisplacement z cache barX v j) (fun h => mixedTimeHistoryScale v j • cache h)) := by
  let F := mixedTimeFreshHistoryMap (H := H) (ι := ι) j sign
  let Δ := mixedTimeHistoryDisplacement z cache barX v j
  let β : H → E := fun h => mixedTimeHistoryScale v j • cache h
  let A := Oracle.estimateQueryRetention prior (s + Real.log (mixedTimeHistoryScale v j))
    (a / mixedTimeHistoryScale v j ^ 2) (barX j) Δ β
  let P := Oracle.displacedEstimatePair (a / mixedTimeHistoryScale v j ^ 2) (barX j) Δ β
  have hF : Measurable F := measurable_id.prodMap (measurePreserving_mixedTimeFreshDirection j sign).measurable
  have hΔ : Measurable Δ := (measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j)
  have hA : MeasurableSet A := Oracle.measurableSet_estimateQueryRetention prior _ _ (barX j) Δ β (hb j) hΔ (hc.const_smul (mixedTimeHistoryScale v j))
  have hP : Measurable P := Oracle.measurable_displacedEstimatePair _ (barX j) Δ β (hb j) hΔ (hc.const_smul (mixedTimeHistoryScale v j))
  have hpre : F ⁻¹' A = mixedTimeSignedRetention prior s v a z cache barX j sign := rfl
  have hcomp : P ∘ F = mixedTimeFreshPair v a z cache barX j sign := by
    funext p
    have hx : barX j p.1 + Δ p.1 = cachedEulerPoint (z p.1) (cache p.1) (mixedTimeHistoryScale v j) := by
      dsimp [Δ, mixedTimeHistoryDisplacement, mixedTimeHistoryNominal]
      module
    change (barX j p.1, Oracle.estimateQuery _ (barX j p.1 + Δ p.1) (β p.1) _) = _
    rw [hx, ← mixedTimeQuery_eq_estimateQuery _ _ _ (mixedTimeHistoryScale_pos v hv j) ha]
    rfl
  rw [← hcomp, ← Measure.map_map hP hF, ← hpre, ← Measure.restrict_map hF hA,
    mixedTimeFreshHistoryMap_law μ j sign]

lemma measurable_mixedTimeFreshPair (v a : ℝ) (z cache : H → E) (barX : Bool → H → E)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j)) (j sign : Bool) :
    Measurable (mixedTimeFreshPair v a z cache barX j sign) := by
  exact ((hb j).comp measurable_fst).prodMk
    (measurable_mixedTimeHistoryQuery (z ∘ Prod.fst) (cache ∘ Prod.fst) Prod.snd
      (hz.comp measurable_fst) (hc.comp measurable_fst) measurable_snd v a j sign)

/-- All four pair bounds hold under the same smaller, unnormalized restriction. -/
theorem mixedTimeCommonPair_domination (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (s v a L c C0 traceBudget : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget)
    (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hsmall : ∀ j, ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L)
    (htrace : ∀ j, ∀ᵐ h ∂μ, (a / mixedTimeHistoryScale v j ^ 2) *
      Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (mixedTimeHistoryScale v j)) (barX j h)) ≤ traceBudget)
    (hnom : ∀ j, μ.map (barX j) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (mixedTimeHistoryScale v j)))
    (j sign : Bool) :
    ((μ.prod ((γ).prod γ)).restrict (mixedTimeCommonRetention prior s v a z cache barX)).map
      (mixedTimeFreshPair v a z cache barX j sign) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        Oracle.localizationCoupling prior (s + Real.log (mixedTimeHistoryScale v j)) (a / mixedTimeHistoryScale v j ^ 2) := by
  have hmono := Measure.map_mono (Measure.restrict_mono_set (μ.prod ((γ).prod γ))
    (mixedTimeCommonRetention_subset_signed prior s v a z cache barX j sign))
    (measurable_mixedTimeFreshPair v a z cache barX hz hc hb j sign)
  apply hmono.trans
  rw [mixedTimeSignedPair_law μ prior s v a hv ha z cache barX hz hc hb j sign]
  exact Oracle.retained_estimate_pair_domination μ prior _ _ L c C0 traceBudget
    (div_pos ha (sq_pos_of_pos (mixedTimeHistoryScale_pos v hv j))) hL hc0 hC hT (barX j)
    (mixedTimeHistoryDisplacement z cache barX v j) (fun h => mixedTimeHistoryScale v j • cache h)
    (hb j) ((measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j))
    (hc.const_smul (mixedTimeHistoryScale v j)) (hsmall j) (htrace j) (hnom j)

theorem mixedTimeSignedRetention_exception_mass (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (s v a L c : ℝ) (hL : 0 < L) (hc0 : 0 < c)
    (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j)) (j sign : Bool)
    (hsmall : ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L) :
    (μ.prod ((γ).prod γ)) (mixedTimeSignedRetention prior s v a z cache barX j sign)ᶜ ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  let A := Oracle.estimateQueryRetention prior (s + Real.log (mixedTimeHistoryScale v j))
    (a / mixedTimeHistoryScale v j ^ 2) (barX j) (mixedTimeHistoryDisplacement z cache barX v j)
    (fun h => mixedTimeHistoryScale v j • cache h)
  have hA : MeasurableSet A := Oracle.measurableSet_estimateQueryRetention prior _ _ _ _ _ (hb j)
    ((measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j)) (hc.const_smul (mixedTimeHistoryScale v j))
  have he := Oracle.estimate_query_exception_mass μ prior _ _ L c hL hc0 (barX j)
    (mixedTimeHistoryDisplacement z cache barX v j) (fun h => mixedTimeHistoryScale v j • cache h)
    (hb j) ((measurable_mixedTimeHistoryNominal z cache hz hc v j).sub (hb j))
    (hc.const_smul (mixedTimeHistoryScale v j)) hsmall
  change (μ.prod γ) Aᶜ ≤ _ at he
  have hF : Measurable (mixedTimeFreshHistoryMap (H := H) (ι := ι) j sign) :=
    measurable_id.prodMap (measurePreserving_mixedTimeFreshDirection j sign).measurable
  rw [← mixedTimeFreshHistoryMap_law μ j sign,
    Measure.map_apply hF hA.compl] at he
  exact he

/-- Discarded mass is a four-event union; their independence is not required. -/
theorem mixedTimeCommonRetention_exception_mass (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (s v a L c : ℝ) (hL : 0 < L) (hc0 : 0 < c)
    (z cache : H → E) (barX : Bool → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hsmall : ∀ j, ∀ᵐ h ∂μ, ‖mixedTimePreShift prior s v a z cache barX j h‖ ^ 2 ≤ c / L) :
    (μ.prod ((γ).prod γ)) (mixedTimeCommonRetention prior s v a z cache barX)ᶜ ≤
      4 * μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  have he (j sign : Bool) := mixedTimeSignedRetention_exception_mass μ prior s v a L c hL hc0
    z cache barX hz hc hb j sign (hsmall j)
  unfold mixedTimeCommonRetention
  simp only [Set.compl_inter]
  have h := (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (he true true) (he true false))) (he false true)))
    (he false false))
  apply h.trans_eq
  ring

end SqrtDiffusion.Tests
