import SqrtDiffusion.Algorithm.NovemberGridScoreHellinger
import SqrtDiffusion.Algorithm.NovemberGridRawVisit

/-! Exact-history expected bad counts, on the same finite comparison law
used by the Hellinger theorem. Disintegrate by a deterministic live site
rather than multiply per-site budgets by the number of possible rounds. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u}
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

/-- A stage-independent local good predicate indexed by the *recorded*
incoming site and chosen level, and seeing the state and predictor output. -/
def rowGoodInput (Good : Site N → Level J → Set (Z × A)) :
    Set (Input N J Z A) :=
  {p | (p.1.2,p.2.2) ∈ Good p.1.1 p.2.1}

def rowGood (Good : Site N → Level J → Set (Z × A)) (i : ℕ) :
    Set (Observed N J Z A i) :=
  (liftedInput i) ⁻¹' rowGoodInput Good

theorem measurableSet_rowGoodInput (Good : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) : MeasurableSet (rowGoodInput Good) := by
  let F : Input N J Z A → (Site N × Level J) × (Z × A) :=
    fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hF : Measurable F :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let G : Set ((Site N × Level J) × (Z × A)) := {p | p.2 ∈ Good p.1.1 p.1.2}
  have hG : G = ⋃ sj : Site N × Level J, {sj} ×ˢ Good sj.1 sj.2 := by
    ext ⟨⟨s,j⟩,za⟩
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨(s,j),rfl,h⟩
    · intro h
      obtain ⟨sj, hs, hj⟩ := Set.mem_iUnion.mp h
      change (s,j) = sj at hs
      subst sj
      exact hj
  have hgm : MeasurableSet G := by
    rw [hG]
    exact MeasurableSet.iUnion (fun sj => (measurableSet_singleton sj).prod (hGood _ _))
  exact hgm.preimage hF

theorem measurableSet_rowGood (Good : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) (i : ℕ) : MeasurableSet (rowGood Good i) :=
  (measurableSet_rowGoodInput Good hGood).preimage (measurable_liftedInput i)

/-- The bad decision at a fixed live site as a function of its actual
unnormalized incoming state and raw tape. -/
def rawBadRow (D : State N Z × Ξ → Draw J A) (Good : Site N → Level J → Set (Z × A))
    (s : Site N) : Set (Z × Ξ) :=
  {p | (p.1,(D ((s,p.1),p.2)).2) ∉ Good s (D ((s,p.1),p.2)).1}

theorem measurableSet_rawBadRow (D : State N Z × Ξ → Draw J A) (hD : Measurable D)
    (Good : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) (s : Site N) :
    MeasurableSet (rawBadRow D Good s) := by
  let F : Z × Ξ → Input N J Z A := fun p => ((s,p.1),D ((s,p.1),p.2))
  have hS : Measurable (fun p : Z × Ξ => (s,p.1)) := measurable_const.prodMk measurable_fst
  have hF : Measurable F := hS.prodMk (hD.comp (hS.prodMk measurable_snd))
  exact (measurableSet_rowGoodInput Good hGood).compl.preimage hF

/-- The exact expected count is a sum of the sitewise *unnormalized* bad
masses. The identity is for any finite truncation and excludes terminal
padding. No assumption of a new independent arrival is made. -/
theorem recorded_badCount_eq_sum_raw_bad
    (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ)) (n : ℕ)
    (Good : Site N → Level J → Set (Z × A)) (hGood : ∀ s j, MeasurableSet (Good s j)) :
    (∫⁻ h, ∑ i : Fin n, badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
      ∂(P.prod T).map (fun v => recorded D pad v n)) =
      ∑ s : Site N, if s.val < N then rawVisitLaw D pad P T n s (rawBadRow D Good s) else 0 := by
  classical
  let L (h : History N J Z A n) := ∑ i : Fin n,
    badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
  let F (i : Fin n) (s : Site N) (v : Sample N Z Ξ) := (v.1 s,v.2 i.val)
  let B (i : Fin n) (s : Site N) := F i s ⁻¹' rawBadRow D Good s ∩ arrivedAt D pad i.val s
  let I (i : Fin n) (s : Site N) (v : Sample N Z Ξ) : ℝ≥0∞ :=
    if s.val < N then (B i s).indicator (fun _ => 1) v else 0
  have hL : Measurable L := Finset.measurable_sum _ (fun i _ =>
    (measurable_badVisitFlag i (measurableSet_rowGood Good hGood i)).comp
      (measurable_recordedAugmentation i n i.isLt))
  have hF (i : Fin n) (s : Site N) : Measurable (F i s) :=
    ((measurable_pi_apply s).comp measurable_fst).prodMk
      ((measurable_pi_apply i.val).comp measurable_snd)
  have hpre (i : Fin n) (s : Site N) : MeasurableSet (F i s ⁻¹' rawBadRow D Good s) :=
    (measurableSet_rawBadRow D hD Good hGood s).preimage (hF i s)
  have hB (i : Fin n) (s : Site N) : MeasurableSet (B i s) :=
    (hpre i s).inter (measurableSet_arrivedAt D pad hD i s)
  have hI (i : Fin n) (s : Site N) : Measurable (I i s) := by
    by_cases hs : s.val < N
    · simpa only [I, hs, ite_true] using (measurable_const (a := (1:ℝ≥0∞))).indicator (hB i s)
    · simp [I,hs,measurable_const]
  have hpoint (i : Fin n) (v : Sample N Z Ξ) :
      badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt (recorded D pad v n)) =
        ∑ s : Site N, I i s v := by
    let s₀ := siteRun D pad v i
    rw [augmentation_recorded_eq_observed, Finset.sum_eq_single s₀]
    · by_cases hs : s₀.val < N
      · simp only [I,hs,ite_true]
        have he : liftedInput i (observed D pad v i) =
            ((s₀,v.1 s₀), D ((s₀,v.1 s₀),v.2 i.val)) := by
          simp [liftedInput, observed, stateAt_recorded, current, drawAt, readState, s₀, hs]
        have hV : v ∈ B i s₀ ↔
            (v.1 s₀,(D ((s₀,v.1 s₀),v.2 i.val)).2) ∉ Good s₀ (D ((s₀,v.1 s₀),v.2 i.val)).1 := by
          simp [B,F,arrivedAt,rawBadRow,s₀]
        simp [badVisitFlag, rowGood, rowGoodInput, Set.indicator, he, hs, hV]
      · simp only [I, hs, ite_false]
        simp [badVisitFlag, liftedInput, observed, stateAt_recorded, current, readState, s₀, hs]
    · intro s _ hne
      have ha : v ∉ arrivedAt D pad i s := fun h => hne h.symm
      have hbs : v ∉ B i s := fun h => ha h.2
      simp [I,hbs]
    · simp
  have hmeasure (i : Fin n) (s : Site N) :
      (∫⁻ v, I i s v ∂P.prod T) =
        if s.val < N then (((P.prod T).restrict (arrivedAt D pad i s)).map (F i s))
          (rawBadRow D Good s) else 0 := by
    by_cases hs : s.val < N
    · simp only [I,hs,ite_true,lintegral_indicator (hB i s),lintegral_const,
        Measure.restrict_apply_univ,one_mul,
        Measure.map_apply (hF i s) (measurableSet_rawBadRow D hD Good hGood s),
        Measure.restrict_apply (hpre i s),B]
    · simp [I,hs]
  change (∫⁻ h, L h ∂(P.prod T).map fun v => recorded D pad v n) = _
  rw [lintegral_map hL (measurable_recorded D pad hD n)]
  calc
    _ = ∫⁻ v, ∑ i : Fin n, ∑ s : Site N, I i s v ∂P.prod T := by
      apply lintegral_congr
      intro v
      exact Finset.sum_congr rfl (fun i _ => hpoint i v)
    _ = ∑ i : Fin n, ∑ s : Site N, ∫⁻ v, I i s v ∂P.prod T := by
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun s _ => hI i s))]
      exact Finset.sum_congr rfl (fun i _ => lintegral_finsetSum _ (fun s _ => hI i s))
    _ = ∑ s : Site N, ∑ i : Fin n, ∫⁻ v, I i s v ∂P.prod T := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s.val < N
      · simp only [hmeasure, hs, ite_true, rawVisitLaw, Measure.sum_apply _ (measurableSet_rawBadRow D hD Good hGood s),
          tsum_fintype,F]
      · simp only [hmeasure, hs, ite_false, Finset.sum_const_zero]

/-- This identity uses the exact Hellinger history, with physical reverse
rows and the actual supplied tape. -/
theorem analyticPanel_exactLaw_badCount_eq_sum_raw_bad
    {ι : Type u} [Fintype ι]
    (D : State N (EuclideanSpace ℝ ι) × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ)
    (S : Kernel (State N (EuclideanSpace ℝ ι)) (Level J))
    (R : Kernel (State N (EuclideanSpace ℝ ι) × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N (EuclideanSpace ℝ ι), x.1.val < N →
      τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] {C eta a b : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N) (n : ℕ)
    (Good : Site N → Level J → Set ((EuclideanSpace ℝ ι) × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) :
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let K := analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N
    (∫⁻ h,∑ i : Fin n,badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
      ∂exactLaw S R pad (pairRows K) (initialMarginal P) n) =
      ∑ s : Site N, if s.val < N then rawVisitLaw D pad P T n s (rawBadRow D Good s) else 0 := by
  dsimp only
  rw [← recorded_law_eq_exactLaw D pad hD _ T τ hT _
    (analyticPanelGrid_markov prior hC hm heta hab hN)
    (analyticPanelGrid_diagonal prior hC hm heta hab hN) S R hrow n]
  exact recorded_badCount_eq_sum_raw_bad D pad hD _ T n Good hGood

variable {W V : Type u} [MeasurableSpace W] [MeasurableSpace V]

/-- The actual selected joint measure drops the selector's seed but keeps
the predictor's original draw. Its total mass is the visit propensity. -/
def selectedVisitTape (Ω : Measure (Z × (W × V)))
    (S : State N Z × W → Level J) (s : Site N) (j : Level J) : Measure (Z × V) :=
  (Ω.restrict {p | S ((s,p.1),p.2.1) = j}).map
    (fun p => (p.1,p.2.2))

/-- Pull the observable good row back through the actual predictor. -/
def predictorBad (predict : (State N Z × Level J) × V → A)
    (Good : Site N → Level J → Set (Z × A)) (s : Site N) (j : Level J) : Set (Z × V) :=
  {p | (p.1,predict (((s,p.1),j),p.2)) ∉ Good s j}

theorem measurableSet_predictorBad (predict : (State N Z × Level J) × V → A)
    (hP : Measurable predict) (Good : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) (s : Site N) (j : Level J) :
    MeasurableSet (predictorBad predict Good s j) := by
  have hK : Measurable (fun p : Z × V => (((s,p.1),j),p.2)) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd
  exact (hGood s j).compl.preimage (measurable_fst.prodMk (hP.comp hK))

/-- Partition the bad row event by the unique selected level; this is a
measure identity, not a union bound or a restart of the predictor. -/
theorem rawBadRow_seededRound_eq_sum_selected
    (Ω : Measure (Z × (W × V)))
    (S : State N Z × W → Level J) (hS : Measurable S)
    (predict : (State N Z × Level J) × V → A) (hP : Measurable predict)
    (Good : Site N → Level J → Set (Z × A))
    (hGood : ∀ s j, MeasurableSet (Good s j)) (s : Site N) :
    Ω (rawBadRow (seededRound S predict) Good s) =
      ∑ j : Level J, selectedVisitTape Ω S s j (predictorBad predict Good s j) := by
  classical
  let F : Z × (W × V) → Z × V := fun p => (p.1,p.2.2)
  let C : Z × (W × V) → Level J := fun p => S ((s,p.1),p.2.1)
  let B (j : Level J) := F ⁻¹' predictorBad predict Good s j ∩ C ⁻¹' {j}
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hC : Measurable C := hS.comp
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hB (j : Level J) : MeasurableSet (B j) :=
    ((measurableSet_predictorBad predict hP Good hGood s j).preimage hF).inter
    ((measurableSet_singleton j).preimage hC)
  have hpair : Pairwise (fun i j : Level J => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((show C x = i from hxi.2).symm.trans (show C x = j from hxj.2))
  have hUnion : rawBadRow (seededRound S predict) Good s = ⋃ j : Level J, B j := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨C p,hp,rfl⟩
    · intro hp
      obtain ⟨j,hj,hCj⟩ := Set.mem_iUnion.mp hp
      change C p = j at hCj
      subst j
      exact hj
  rw [hUnion, measure_iUnion hpair hB, tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have hPred := measurableSet_predictorBad predict hP Good hGood s j
  rw [selectedVisitTape, Measure.map_apply hF hPred, Measure.restrict_apply (hPred.preimage hF)]
  rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath
