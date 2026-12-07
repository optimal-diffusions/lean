import SqrtDiffusion.Algorithm.RetainedAssembly.StagewiseSeeds

/-! # Stagewise first-failure accounting on the seed space (task N0, parts 2 and 3)

Continuation of `StagewiseSeeds.lean`.  Events of `H × (∀ t, G t)` are classified by the stages on
which they depend (`ApproxAsmDependsBefore`, `ApproxAsmDependsThrough`).  A *retained set* of stage
`t` depends only on the starting point and the draws of earlier stages; an event *at* stage `t`
depends on the draws up to and including stage `t`.

* `approxAsm_fresh_fubini`: `(μ ⊗ ν)(R ∩ B) = ∫⁻_R γ_t{g | exceptional} d(μ ⊗ ν)`.
* `approxAsm_fresh_le_const`: the application of `Tests.measure_retainedFailure_le_const`.
* `approxAsm_measure_iUnion_eq_sum_firstFailure`, `approxAsm_union_fail_le`: the finite sum over
  stages; each stage contributes `δ_t * (μ ⊗ ν)(retained set of stage t)`, and the retained set is
  *reached, all earlier tests accepted, and no earlier exceptional event*.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.RetainedAssembly
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section Dependence

variable {T : Type*} [LinearOrder T] [Fintype T] {G : T → Type*} [∀ t, MeasurableSpace (G t)]
  {H : Type*} [MeasurableSpace H]

/-- The set depends only on the starting point and the draws of the stages strictly before `t`. -/
def ApproxAsmDependsBefore (t : T) (A : Set (H × ∀ u, G u)) : Prop :=
  ∀ (x : H) (f f' : ∀ u, G u), (∀ u, u < t → f u = f' u) → ((x, f) ∈ A ↔ (x, f') ∈ A)

/-- The set depends only on the starting point and the draws of the stages up to `t`. -/
def ApproxAsmDependsThrough (t : T) (A : Set (H × ∀ u, G u)) : Prop :=
  ∀ (x : H) (f f' : ∀ u, G u), (∀ u, u ≤ t → f u = f' u) → ((x, f) ∈ A ↔ (x, f') ∈ A)

theorem ApproxAsmDependsBefore.through {t : T} {A : Set (H × ∀ u, G u)}
    (h : ApproxAsmDependsBefore t A) : ApproxAsmDependsThrough t A :=
  fun x f f' hff => h x f f' fun u hu => hff u hu.le

theorem ApproxAsmDependsThrough.before {u t : T} (hut : u < t) {A : Set (H × ∀ u, G u)}
    (h : ApproxAsmDependsThrough u A) : ApproxAsmDependsBefore t A :=
  fun x f f' hff => h x f f' fun v hv => hff v (lt_of_le_of_lt hv hut)

theorem ApproxAsmDependsThrough.inter {t : T} {A B : Set (H × ∀ u, G u)}
    (hA : ApproxAsmDependsThrough t A) (hB : ApproxAsmDependsThrough t B) :
    ApproxAsmDependsThrough t (A ∩ B) :=
  fun x f f' hff => and_congr (hA x f f' hff) (hB x f f' hff)

theorem ApproxAsmDependsBefore.inter {t : T} {A B : Set (H × ∀ u, G u)}
    (hA : ApproxAsmDependsBefore t A) (hB : ApproxAsmDependsBefore t B) :
    ApproxAsmDependsBefore t (A ∩ B) :=
  fun x f f' hff => and_congr (hA x f f' hff) (hB x f f' hff)

/-- A measurable set depending only on the earlier stages is a preimage of a measurable set of
pre-draw points `(starting point, earlier draws)`. -/
theorem approxAsm_exists_before (d : ∀ u, G u) (t : T) {A : Set (H × ∀ u, G u)}
    (hA : MeasurableSet A) (hdep : ApproxAsmDependsBefore t A) :
    ∃ R : Set (H × ApproxAsmPast G t), MeasurableSet R ∧ A = approxAsmHist t ⁻¹' R := by
  refine ⟨{x | (x.1, approxAsmFillPast d t x.2) ∈ A}, ?_, ?_⟩
  · exact hA.preimage (measurable_fst.prodMk
      ((approxAsm_measurable_fillPast d t).comp measurable_snd))
  · ext ⟨x, f⟩
    simp only [mem_preimage, mem_ofPred_eq, approxAsmHist]
    exact hdep x f _ fun u hu => (approxAsm_fillPast_pastMap d t f u hu).symm

/-- A measurable set depending only on the draws up to `t` is a preimage of a measurable set of
`((starting point, earlier draws), draw of stage t)`. -/
theorem approxAsm_exists_through (d : ∀ u, G u) (t : T) {B : Set (H × ∀ u, G u)}
    (hB : MeasurableSet B) (hdep : ApproxAsmDependsThrough t B) :
    ∃ B' : Set ((H × ApproxAsmPast G t) × G t), MeasurableSet B' ∧
      B = approxAsmHistFresh t ⁻¹' B' := by
  refine ⟨{x | (x.1.1, Function.update (approxAsmFillPast d t x.1.2) t x.2) ∈ B}, ?_, ?_⟩
  · refine hB.preimage (measurable_fst.comp measurable_fst |>.prodMk ?_)
    exact measurable_update'.comp (((approxAsm_measurable_fillPast d t).comp (measurable_snd.comp
      measurable_fst)).prodMk measurable_snd)
  · ext ⟨x, f⟩
    simp only [mem_preimage, mem_ofPred_eq, approxAsmHistFresh, approxAsmHist]
    refine hdep x f _ fun u hu => ?_
    rcases hu.lt_or_eq with hlt | rfl
    · rw [Function.update_of_ne hlt.ne, approxAsm_fillPast_pastMap d t f u hlt]
    · simp

/-- A measurable function of (starting point, seeds) reading only the draws of earlier stages is a
measurable function of the pre-draw point `(starting point, earlier draws)`. -/
theorem approxAsm_exists_before_fun (d : ∀ u, G u) (t : T) {β : Type*} [MeasurableSpace β]
    {F : H × (∀ u, G u) → β} (hF : Measurable F)
    (hdep : ∀ (x : H) (f f' : ∀ u, G u), (∀ u, u < t → f u = f' u) → F (x, f) = F (x, f')) :
    ∃ X : H × ApproxAsmPast G t → β, Measurable X ∧ F = X ∘ approxAsmHist t := by
  refine ⟨fun x => F (x.1, approxAsmFillPast d t x.2), ?_, ?_⟩
  · exact hF.comp (measurable_fst.prodMk ((approxAsm_measurable_fillPast d t).comp measurable_snd))
  · funext ⟨x, f⟩
    exact hdep x f _ fun u hu => (approxAsm_fillPast_pastMap d t f u hu).symm

end Dependence

section Fubini

variable {T : Type*} [LinearOrder T] [Fintype T] {G : T → Type*} [∀ t, MeasurableSpace (G t)]
  (γ : ∀ t, Measure (G t)) [∀ t, IsProbabilityMeasure (γ t)]
  {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]

/-- The fresh draw of stage `t` has law `γ t` on every pre-draw point: the exceptional slice of an
event `B` at the pre-draw point `q` replaces the draw of stage `t` by `g`. -/
def approxAsmSlice (t : T) (B : Set (H × ∀ u, G u)) (q : H × ∀ u, G u) : ℝ≥0∞ :=
  γ t {g | (q.1, Function.update q.2 t g) ∈ B}

/-- **Fresh-seed Fubini identity.**  For a measurable retained set `R` depending only on the earlier
stages and a measurable event `B` depending on the stages up to `t`,
`(μ ⊗ ν)(R ∩ B) = ∫⁻_R γ_t{g | (point, draws with the draw of stage t replaced by g) ∈ B} d(μ ⊗ ν)`,
with the unnormalized restriction of `μ ⊗ ν` to `R`. -/
theorem approxAsm_fresh_fubini (d : ∀ u, G u) (t : T)
    {R B : Set (H × ∀ u, G u)} (hR : MeasurableSet R) (hB : MeasurableSet B)
    (hRd : ApproxAsmDependsBefore t R) (hBd : ApproxAsmDependsThrough t B) :
    (μ.prod (Measure.pi γ)) (R ∩ B) =
      ∫⁻ q in R, approxAsmSlice γ t B q ∂(μ.prod (Measure.pi γ)) := by
  obtain ⟨R', hR', rfl⟩ := approxAsm_exists_before d t hR hRd
  obtain ⟨B', hB', rfl⟩ := approxAsm_exists_through d t hB hBd
  have hmp := approxAsm_measurePreserving_hist γ μ t
  have hpast : (approxAsmHist t ⁻¹' R') ∩ (approxAsmHistFresh t ⁻¹' B') =
      approxAsmHistFresh t ⁻¹' (R' ×ˢ univ ∩ B') := by
    ext q; simp [approxAsmHistFresh]
  rw [hpast]
  have h1 : (μ.prod (Measure.pi γ)) (approxAsmHistFresh t ⁻¹' (R' ×ˢ univ ∩ B')) =
      ((μ.prod (approxAsmPastLaw γ t)).prod (γ t)) (R' ×ˢ univ ∩ B') :=
    (approxAsm_measurePreserving_histFresh γ μ t).measure_preimage
      ((hR'.prod MeasurableSet.univ).inter hB').nullMeasurableSet
  rw [h1]
  have h2 : ((μ.prod (approxAsmPastLaw γ t)).prod (γ t)) (R' ×ˢ univ ∩ B') =
      ∫⁻ x in R', γ t (Prod.mk x ⁻¹' B') ∂(μ.prod (approxAsmPastLaw γ t)) := by
    rw [Measure.prod_apply ((hR'.prod MeasurableSet.univ).inter hB'),
      ← lintegral_indicator hR']
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ R'
    · simp [hx, Set.indicator, preimage, Set.mem_inter_iff]
    · simp [hx, Set.indicator, preimage]
  rw [h2, ← hmp.setLIntegral_comp_preimage hR'
    (measurable_measure_prodMk_left hB')]
  refine setLIntegral_congr_fun (hmp.measurable hR') fun q _ => ?_
  unfold approxAsmSlice
  congr 1
  ext g
  simp only [mem_preimage, mem_ofPred_eq, approxAsmHistFresh, approxAsmHist]
  have : approxAsmPastMap t (Function.update q.2 t g) = approxAsmPastMap t q.2 := by
    funext u
    simp [approxAsmPastMap, Function.update_of_ne u.2.ne]
  rw [this, Function.update_self]

/-- **Identification with `Tests.retainedFailure`.**  In pre-draw coordinates the event
"retained and exceptional at stage `t`" is `Tests.retainedFailure R' B'` for the constant kernel
`γ t`, and its mass under `μ ⊗ ν` is `((μ ⊗ past law) ⊗ₘ const γ_t)(retainedFailure R' B')`. -/
theorem approxAsm_measure_eq_retainedFailure (t : T) {R' : Set (H × ApproxAsmPast G t)}
    {B' : Set ((H × ApproxAsmPast G t) × G t)} (hR' : MeasurableSet R') (hB' : MeasurableSet B') :
    (μ.prod (Measure.pi γ)) (approxAsmHist t ⁻¹' R' ∩ approxAsmHistFresh t ⁻¹' B') =
      ((μ.prod (approxAsmPastLaw γ t)) ⊗ₘ
        Kernel.const (H × ApproxAsmPast G t) (γ t)) (Tests.retainedFailure R' B') := by
  have hpast : (approxAsmHist t ⁻¹' R') ∩ (approxAsmHistFresh t ⁻¹' B') =
      approxAsmHistFresh t ⁻¹' (Tests.retainedFailure R' B') := by
    ext q; simp [Tests.retainedFailure, approxAsmHistFresh]
  rw [hpast, (approxAsm_measurePreserving_histFresh γ μ t).measure_preimage
    (Tests.measurableSet_retainedFailure hR' hB').nullMeasurableSet, Measure.compProd_const]

/-- **The application of `Tests.measure_retainedFailure_le_const`** to the fresh draw of stage `t`:
a fresh-draw bound `δ` at every retained pre-draw point bounds the retained exceptional mass by `δ`
times the retained mass of reaching the stage. -/
theorem approxAsm_retainedFailure_le_const (t : T) {R' : Set (H × ApproxAsmPast G t)}
    {B' : Set ((H × ApproxAsmPast G t) × G t)} (hR' : MeasurableSet R') (hB' : MeasurableSet B')
    (δ : ℝ≥0∞) (hδ : ∀ x ∈ R', γ t {g | (x, g) ∈ B'} ≤ δ) :
    (μ.prod (Measure.pi γ)) (approxAsmHist t ⁻¹' R' ∩ approxAsmHistFresh t ⁻¹' B') ≤
      δ * (μ.prod (Measure.pi γ)) (approxAsmHist t ⁻¹' R') := by
  rw [approxAsm_measure_eq_retainedFailure γ μ t hR' hB',
    (approxAsm_measurePreserving_hist γ μ t).measure_preimage hR'.nullMeasurableSet]
  exact Tests.measure_retainedFailure_le_const (μ.prod (approxAsmPastLaw γ t))
    (Kernel.const _ (γ t)) R' B' hR' hB' δ (by simpa using hδ)

/-- **Per-stage first-failure bound** (the application of
`Tests.measure_retainedFailure_le_const`): if at every retained pre-draw point the fresh draw of
stage `t` lands in the exceptional set with probability at most `δ`, then the retained mass of
the exceptional event is at most `δ` times the retained mass of reaching the stage. -/
theorem approxAsm_fresh_le_const (d : ∀ u, G u) (t : T)
    {R B : Set (H × ∀ u, G u)} (hR : MeasurableSet R) (hB : MeasurableSet B)
    (hRd : ApproxAsmDependsBefore t R) (hBd : ApproxAsmDependsThrough t B) (δ : ℝ≥0∞)
    (hδ : ∀ q ∈ R, approxAsmSlice γ t B q ≤ δ) :
    (μ.prod (Measure.pi γ)) (R ∩ B) ≤ δ * (μ.prod (Measure.pi γ)) R := by
  rw [approxAsm_fresh_fubini γ μ d t hR hB hRd hBd]
  calc ∫⁻ q in R, approxAsmSlice γ t B q ∂(μ.prod (Measure.pi γ))
      ≤ ∫⁻ _ in R, δ ∂(μ.prod (Measure.pi γ)) :=
        setLIntegral_mono' hR hδ
    _ = δ * (μ.prod (Measure.pi γ)) R := by rw [setLIntegral_const]

/-- The same bound with an arbitrary measurable weight `w` on the retained points (for example the
integrated score error bound, which holds only on average over the pre-draw point). -/
theorem approxAsm_fresh_le_lintegral (d : ∀ u, G u) (t : T)
    {R B : Set (H × ∀ u, G u)} (hR : MeasurableSet R) (hB : MeasurableSet B)
    (hRd : ApproxAsmDependsBefore t R) (hBd : ApproxAsmDependsThrough t B)
    (w : H × (∀ u, G u) → ℝ≥0∞) (hw : ∀ q ∈ R, approxAsmSlice γ t B q ≤ w q) :
    (μ.prod (Measure.pi γ)) (R ∩ B) ≤ ∫⁻ q in R, w q ∂(μ.prod (Measure.pi γ)) := by
  rw [approxAsm_fresh_fubini γ μ d t hR hB hRd hBd]
  exact setLIntegral_mono' hR hw

/-- **Conditional law of the fresh draw.**  Restricted to a retained set `R` (depending only on
the earlier stages) and split as (pre-draw point, draw of stage `t`), the product law is the
product of the restricted pre-draw law and `γ t`. -/
theorem approxAsm_retained_conditional_law (d : ∀ u, G u) (t : T)
    {R : Set (H × ∀ u, G u)} (hR : MeasurableSet R) (hRd : ApproxAsmDependsBefore t R) :
    ∃ R' : Set (H × ApproxAsmPast G t), MeasurableSet R' ∧ R = approxAsmHist t ⁻¹' R' ∧
      ((μ.prod (Measure.pi γ)).restrict R).map (approxAsmHistFresh t) =
        ((μ.prod (approxAsmPastLaw γ t)).restrict R').prod (γ t) := by
  obtain ⟨R', hR', rfl⟩ := approxAsm_exists_before d t hR hRd
  exact ⟨R', hR', rfl, approxAsm_retained_histFresh_map γ μ t hR'⟩

/-- **Law of a pre-draw quantity under a retained restriction.**  For a measurable pre-draw
function `X` (for example the nominal point of stage `t`) and a measurable set `R'` of pre-draw
points, the law of `X` under the unnormalized restriction of `μ ⊗ ν` to the retained set is the law
of `X` under `(μ ⊗ past law).restrict R'`; the draws of stage `t` and later play no role. -/
theorem approxAsm_retained_map_pre (t : T) {R : Set (H × ApproxAsmPast G t)} (hR : MeasurableSet R)
    {β : Type*} [MeasurableSpace β] {X : H × ApproxAsmPast G t → β} (hX : Measurable X) :
    ((μ.prod (Measure.pi γ)).restrict (approxAsmHist t ⁻¹' R)).map (X ∘ approxAsmHist t) =
      ((μ.prod (approxAsmPastLaw γ t)).restrict R).map X := by
  have hmp := approxAsm_measurePreserving_hist γ μ t
  rw [← Measure.map_map hX (approxAsm_measurable_hist t),
    ← Measure.restrict_map hmp.measurable hR, hmp.map_eq]

/-- The retained mass of a set of starting points: if `R ⊆ S × univ` then the starting-point
marginal of the restricted product measure is dominated by `μ.restrict S`. -/
theorem approxAsm_retained_startMarginal_le {S : Set H} (hS : MeasurableSet S)
    {R : Set (H × ∀ u, G u)} (hRS : R ⊆ Prod.fst ⁻¹' S) :
    ((μ.prod (Measure.pi γ)).restrict R).map Prod.fst ≤ μ.restrict S := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply measurable_fst hA]
  calc ((μ.prod (Measure.pi γ)).restrict R) (Prod.fst ⁻¹' A)
      ≤ (μ.prod (Measure.pi γ)) (Prod.fst ⁻¹' A ∩ R) := by
        rw [Measure.restrict_apply (hA.preimage measurable_fst)]
    _ ≤ (μ.prod (Measure.pi γ)) (Prod.fst ⁻¹' (A ∩ S)) := by
        apply measure_mono
        intro q hq
        exact ⟨hq.1, hRS hq.2⟩
    _ = (μ.restrict S) A := by
        rw [Measure.restrict_apply hA]
        exact measurePreserving_fst.measure_preimage (hA.inter hS).nullMeasurableSet

/-- Starting-point mass of a retained set. -/
theorem approxAsm_retained_mass_le {S : Set H} (hS : MeasurableSet S) {R : Set (H × ∀ u, G u)}
    (hRS : R ⊆ Prod.fst ⁻¹' S) : (μ.prod (Measure.pi γ)) R ≤ μ S := by
  calc (μ.prod (Measure.pi γ)) R ≤ (μ.prod (Measure.pi γ)) (Prod.fst ⁻¹' S) := measure_mono hRS
    _ = μ S := measurePreserving_fst.measure_preimage hS.nullMeasurableSet

end Fubini

section Hook

variable {T : Type*} [LinearOrder T] [Fintype T] {Ω : Type*} [MeasurableSpace Ω]

/-- No earlier stage has failed. -/
def approxAsmPriorSuccess (fail : T → Set Ω) (t : T) : Set Ω := {q | ∀ u, u < t → q ∉ fail u}

/-- The stage `t` fails and no earlier stage failed. -/
def approxAsmFirstFailure (fail : T → Set Ω) (t : T) : Set Ω :=
  approxAsmPriorSuccess fail t ∩ fail t

theorem approxAsm_measurableSet_priorSuccess (fail : T → Set Ω) (hf : ∀ t, MeasurableSet (fail t))
    (t : T) : MeasurableSet (approxAsmPriorSuccess fail t) := by
  have : approxAsmPriorSuccess fail t = ⋂ u : T, ⋂ (_ : u < t), (fail u)ᶜ := by
    ext q; simp [approxAsmPriorSuccess]
  rw [this]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => (hf u).compl

theorem approxAsm_firstFailure_pairwiseDisjoint (fail : T → Set Ω) :
    Pairwise fun t u => Disjoint (approxAsmFirstFailure fail t) (approxAsmFirstFailure fail u) := by
  intro t u htu
  refine Set.disjoint_left.mpr fun q ht hu => ?_
  rcases lt_or_gt_of_ne htu with h | h
  · exact hu.1 t h ht.2
  · exact ht.1 u h hu.2

theorem approxAsm_iUnion_firstFailure (fail : T → Set Ω) :
    (⋃ t, approxAsmFirstFailure fail t) = ⋃ t, fail t := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨t, ht⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨t, ht.2⟩
  · intro h
    obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp h
    have hne : (Finset.univ.filter fun t => q ∈ fail t).Nonempty :=
      ⟨t₀, by simpa using ht₀⟩
    set t := (Finset.univ.filter fun t => q ∈ fail t).min' hne with ht
    have hmem : t ∈ (Finset.univ.filter fun t => q ∈ fail t) := Finset.min'_mem _ hne
    refine mem_iUnion.mpr ⟨t, ?_, by simpa using hmem⟩
    intro u hu hq
    have : t ≤ u := Finset.min'_le _ _ (by simpa using hq)
    exact absurd hu (not_lt.mpr this)

/-- **Finite first-failure partition over the stages.**  The probability of any failure is the sum
over the stages of the mass of "stage `t` fails and no earlier stage failed". -/
theorem approxAsm_measure_iUnion_eq_sum_firstFailure (ν : Measure Ω) (fail : T → Set Ω)
    (hf : ∀ t, MeasurableSet (fail t)) :
    ν (⋃ t, fail t) = ∑ t, ν (approxAsmFirstFailure fail t) := by
  rw [← approxAsm_iUnion_firstFailure fail, measure_iUnion (approxAsm_firstFailure_pairwiseDisjoint fail)
    (fun t => (approxAsm_measurableSet_priorSuccess fail hf t).inter (hf t)), tsum_fintype]

end Hook

section Application

variable {T : Type*} [LinearOrder T] [Fintype T] {G : T → Type*} [∀ t, MeasurableSpace (G t)]
  (γ : ∀ t, Measure (G t)) [∀ t, IsProbabilityMeasure (γ t)]
  {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]

/-- The retained set of stage `t`: the stage is reached and all earlier tests accepted
(`reach t`, depending only on the earlier stages), and no earlier stage had an exceptional event
(`flag u ∩ reach u` for `u < t`). -/
def approxAsmRetained (reach flag : T → Set (H × ∀ u, G u)) (t : T) : Set (H × ∀ u, G u) :=
  reach t ∩ approxAsmPriorSuccess (fun u => reach u ∩ flag u) t

theorem approxAsm_measurableSet_retained {reach flag : T → Set (H × ∀ u, G u)}
    (hr : ∀ t, MeasurableSet (reach t)) (hf : ∀ t, MeasurableSet (flag t)) (t : T) :
    MeasurableSet (approxAsmRetained reach flag t) :=
  (hr t).inter (approxAsm_measurableSet_priorSuccess _ (fun u => (hr u).inter (hf u)) t)

theorem approxAsm_dependsBefore_retained {reach flag : T → Set (H × ∀ u, G u)}
    (hrd : ∀ t, ApproxAsmDependsBefore t (reach t))
    (hfd : ∀ t, ApproxAsmDependsThrough t (flag t)) (t : T) :
    ApproxAsmDependsBefore t (approxAsmRetained reach flag t) := by
  refine (hrd t).inter ?_
  intro x f f' hff
  unfold approxAsmPriorSuccess
  simp only [mem_ofPred_eq]
  refine forall_congr' fun u => forall_congr' fun hu => not_congr ?_
  have h1 := (hrd u).through x f f' fun v hv => hff v (lt_of_le_of_lt hv hu)
  have h2 := hfd u x f f' fun v hv => hff v (lt_of_le_of_lt hv hu)
  exact and_congr h1 h2

/-- **First-failure accounting hook (`Tests.firstFailure`, `Tests.measure_retainedFailure_le_const`
stage by stage).**  Let `reach t` be the measurable set of (starting point, seeds) at which stage `t`
is reached with all earlier tests accepted (depending only on the starting point and the draws of
earlier stages) and `flag t` the exceptional event of stage `t` (depending on the draws up to and
including stage `t`).  If at every retained point the fresh draw of stage `t` falls into the
exceptional set with probability at most `δ t`, then the probability that some reached stage has an
exceptional event is at most `∑ t, δ t * (μ ⊗ ν)(retained set of t)`, a finite sum over the
stages. -/
theorem approxAsm_union_fail_le (d : ∀ u, G u) (reach flag : T → Set (H × ∀ u, G u))
    (hr : ∀ t, MeasurableSet (reach t)) (hf : ∀ t, MeasurableSet (flag t))
    (hrd : ∀ t, ApproxAsmDependsBefore t (reach t))
    (hfd : ∀ t, ApproxAsmDependsThrough t (flag t)) (δ : T → ℝ≥0∞)
    (hδ : ∀ t, ∀ q ∈ approxAsmRetained reach flag t, approxAsmSlice γ t (flag t) q ≤ δ t) :
    (μ.prod (Measure.pi γ)) (⋃ t, reach t ∩ flag t) ≤
      ∑ t, δ t * (μ.prod (Measure.pi γ)) (approxAsmRetained reach flag t) := by
  rw [approxAsm_measure_iUnion_eq_sum_firstFailure _ (fun t => reach t ∩ flag t)
    (fun t => (hr t).inter (hf t))]
  refine Finset.sum_le_sum fun t _ => ?_
  have he : approxAsmFirstFailure (fun u => reach u ∩ flag u) t =
      approxAsmRetained reach flag t ∩ flag t := by
    ext q
    simp only [approxAsmFirstFailure, approxAsmRetained, mem_inter_iff]
    tauto
  rw [he]
  exact approxAsm_fresh_le_const γ μ d t (approxAsm_measurableSet_retained hr hf t) (hf t)
    (approxAsm_dependsBefore_retained hrd hfd t) (hfd t) (δ t) (hδ t)

/-- The same hook with the retained masses bounded through the starting points: if `reach t` only
contains seeds over starting points in `S t`, stage `t` contributes at most `δ t * μ (S t)`. -/
theorem approxAsm_union_fail_le_start (d : ∀ u, G u) (reach flag : T → Set (H × ∀ u, G u))
    (hr : ∀ t, MeasurableSet (reach t)) (hf : ∀ t, MeasurableSet (flag t))
    (hrd : ∀ t, ApproxAsmDependsBefore t (reach t))
    (hfd : ∀ t, ApproxAsmDependsThrough t (flag t)) (δ : T → ℝ≥0∞)
    (hδ : ∀ t, ∀ q ∈ approxAsmRetained reach flag t, approxAsmSlice γ t (flag t) q ≤ δ t)
    (S : T → Set H) (hS : ∀ t, MeasurableSet (S t)) (hRS : ∀ t, reach t ⊆ Prod.fst ⁻¹' S t) :
    (μ.prod (Measure.pi γ)) (⋃ t, reach t ∩ flag t) ≤ ∑ t, δ t * μ (S t) := by
  refine (approxAsm_union_fail_le γ μ d reach flag hr hf hrd hfd δ hδ).trans ?_
  refine Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl ?_
  exact approxAsm_retained_mass_le γ μ (hS t)
    (fun q hq => hRS t hq.1)

end Application

end SqrtDiffusion.Algorithm.RetainedAssembly
