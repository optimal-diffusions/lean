import SqrtDiffusion.Algorithm.NovemberGridBadCount

/-! Three independent sources of a bad observed row: no starting
certificate at the selected level, failed Picard retention inside that
starting set, and failed implementation on the retained fresh seed.
The last two can be bounded under the nominal deterministic channel law. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A W V : Type u}
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace V]

/-- Measurable good rows: retained analytic start and successful returned
predictor at the same selected site and level. -/
def retainedPredictorGood (R : Site N → Level J → Set Z)
    (GoodPredictor : Site N → Level J → Set (Z × A)) (s : Site N) (j : Level J) :
    Set (Z × A) :=
  (R s j ×ˢ univ) ∩ GoodPredictor s j

theorem measurableSet_retainedPredictorGood
    (R : Site N → Level J → Set Z) (hR : ∀ s j, MeasurableSet (R s j))
    (GoodPredictor : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (GoodPredictor s j)) (s : Site N) (j : Level J) :
    MeasurableSet (retainedPredictorGood R GoodPredictor s j) :=
  ((hR s j).prod MeasurableSet.univ).inter (hGood s j)

/-- Charge the nominal loss inside the starting set and the predictor loss
on the retained nominal product only. The source loss is already the actual
selected subprobability, so can be summed over levels without recharging a
common nominal exception at each level. -/
theorem product_badPredictor_le_source_retain_seed
    (M Q : Measure Z) [IsFiniteMeasure Q] (hM : M ≤ Q) (ν : Measure V) [IsProbabilityMeasure ν]
    (initial retained : Set Z) (Bad : Set (Z × V)) (hBad : MeasurableSet Bad)
    (BadTotal : Set (Z × V))
    (hBadSub : BadTotal ⊆ (retainedᶜ ×ˢ univ) ∪ ((retained ×ˢ univ) ∩ Bad))
    {bRet bPred : ℝ≥0∞} (hRet : Q (initial \ retained) ≤ bRet)
    (hPred : ((Q.restrict retained).prod ν) Bad ≤ bPred) :
    (M.prod ν) BadTotal ≤ (M.prod ν) (initialᶜ ×ˢ univ)+(bRet+bPred) := by
  have hSub : BadTotal ⊆ (initialᶜ ×ˢ (univ : Set V)) ∪
      (((initial \ retained) ×ˢ univ) ∪ ((retained ×ˢ univ) ∩ Bad)) := by
    rintro ⟨z,v⟩ h
    rcases hBadSub h with h | h
    · by_cases hz : z ∈ initial
      · exact Or.inr (Or.inl ⟨⟨hz,h.1⟩,h.2⟩)
      · exact Or.inl ⟨hz,h.2⟩
    · exact Or.inr (Or.inr h)
  let _ : IsFiniteMeasure M := isFiniteMeasure_of_le _ hM
  have hR : (M.prod ν) ((initial \ retained) ×ˢ univ) ≤ bRet := by
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact (Measure.le_iff'.1 hM _).trans hRet
  have hP : (M.prod ν) ((retained ×ˢ univ) ∩ Bad) ≤ bPred := by
    rw [inter_comm, ← Measure.restrict_apply hBad, ← Measure.restrict_prod_eq_prod_univ]
    exact (Measure.le_iff'.1 (Measure.prod_mono (Measure.restrict_mono Subset.rfl hM) le_rfl) _).trans hPred
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hR hP))))

/-- Put the three budgets together on the *exact* analytic comparison
history, using the actual seeded selector and predictor. The only inputs
are per-site source totals, deterministic per-candidate retained
exclusions, and nominal predictor-seed budgets. -/
theorem analyticPanel_exactLaw_badCount_le_source_retain_seed
    {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] {C eta a b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N) (n : ℕ)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (S : State N (EuclideanSpace ℝ ι) × W → Level J) (hS : Measurable S)
    (predict : (State N (EuclideanSpace ℝ ι) × Level J) × V → A) (hP : Measurable predict)
    (pad : Draw J A)
    (initial retained : Site N → Level J → Set (EuclideanSpace ℝ ι))
    (hR : ∀ s j, MeasurableSet (retained s j))
    (GoodPredictor : Site N → Level J → Set ((EuclideanSpace ℝ ι) × A))
    (hGood : ∀ s j, MeasurableSet (GoodPredictor s j))
    (BSource : Site N → ℝ≥0∞) (BRet BPred : Site N → Level J → ℝ≥0∞) :
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let K := analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N
    let D := seededRound S predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let Good := retainedPredictorGood retained GoodPredictor
    (∀ s : Site N, s.val < N →
      (∑ j : Level J, selectedVisitTape (rawVisitLaw D pad P T n s) S s j
        ((initial s j)ᶜ ×ˢ univ)) ≤ BSource s) →
    (∀ s : Site N, s.val < N → ∀ j : Level J,
      Channel.outputLaw prior (uniformClock a b s) (initial s j \ retained s j) ≤ BRet s j) →
    (∀ s : Site N, s.val < N → ∀ j : Level J,
      ((Channel.outputLaw prior (uniformClock a b s)).restrict (retained s j)).prod ν
        (predictorBad predict GoodPredictor s j) ≤ BPred s j) →
    (∫⁻ h, ∑ i : Fin n, badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw (seededReadout μ S hS) (seededReadout ν predict hP) pad (pairRows K) (initialMarginal P) n) ≤
      ∑ s : Site N, if s.val < N then BSource s+∑ j : Level J, (BRet s j+BPred s j) else 0 := by
  dsimp only
  intro hSource hRet hPred
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let D := seededRound S predict
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let Good := retainedPredictorGood retained GoodPredictor
  have hGM := measurableSet_retainedPredictorGood retained hR GoodPredictor hGood
  have hD : Measurable D := measurable_seededRound S predict hS hP
  rw [analyticPanel_exactLaw_badCount_eq_sum_raw_bad D pad hD T (μ.prod ν)
    (freshCuts_infinitePi _) (seededReadout μ S hS) (seededReadout ν predict hP)
    (fun x _ => seededRound_joint_row μ ν S predict hS hP x)
    prior hC hm heta hab hN n Good hGM]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s.val < N
  · simp only [hs,ite_true]
    let Q := Channel.outputLaw prior (uniformClock a b s)
    let Ω := rawVisitLaw D pad P T n s
    let Vj := selectedVisitTape Ω S s
    let M (j : Level J) := selectedStart (liveStart D pad P T n s) (seededReadout μ S hS) s j
    have hVj (j : Level J) : Vj j = (M j).prod ν :=
      rawVisit_selected_predSeed μ ν D pad hD P S hS n s hs j
    have hDom (j : Level J) : M j ≤ Q := by
      simpa only [selectedStart_prod_map_fst] using
        analyticPanel_selectedStart_le_channel prior hC hm heta hab hN D pad T
          (seededReadout μ S hS) n s j ν
    change Ω (rawBadRow D Good s) ≤ _
    rw [rawBadRow_seededRound_eq_sum_selected Ω S hS predict hP Good hGM s]
    calc
      _ ≤ ∑ j : Level J, (Vj j ((initial s j)ᶜ ×ˢ univ)+(BRet s j+BPred s j)) := by
        apply Finset.sum_le_sum
        intro j _
        change Vj j (predictorBad predict Good s j) ≤
          Vj j ((initial s j)ᶜ ×ˢ univ)+(BRet s j+BPred s j)
        rw [hVj j]
        apply product_badPredictor_le_source_retain_seed _ Q (hDom j) ν
          (initial s j) (retained s j) (predictorBad predict GoodPredictor s j)
          (measurableSet_predictorBad predict hP GoodPredictor hGood s j)
          (predictorBad predict Good s j) ?_ (hRet s hs j) (hPred s hs j)
        rintro ⟨z,v⟩ h
        by_cases hz : z ∈ retained s j
        · exact Or.inr ⟨⟨hz,mem_univ _⟩,fun hp => h ⟨⟨hz,mem_univ _⟩,hp⟩⟩
        · exact Or.inl ⟨hz,mem_univ _⟩
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hSource s hs) le_rfl
  · simp [hs]

end SqrtDiffusion.NovemberGridPadding.SinglePath
