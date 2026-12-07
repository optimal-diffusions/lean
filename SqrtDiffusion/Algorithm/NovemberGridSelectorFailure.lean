import SqrtDiffusion.Algorithm.NovemberGridRawVisit

/-! Account for a selector's own threshold failure *before* discarding
its probe bank. The output level partitions the bad event. Repeatedly
bounding each output level by the whole nominal bad event would introduce
a spurious factor equal to the number of levels. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

/-- The sum of actual selected start-only bad events over the selected
levels is exactly one event of the preselector start and seed. -/
theorem sum_selected_start_bad_eq_preSelector
    {X W V I : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace V]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    (Ω : Measure (X × (W × V)))
    (S : X × W → I) (hS : Measurable S)
    (bad : I → Set X) (hbad : ∀ j, MeasurableSet (bad j)) :
    let G : X × (W × V) → X × W := fun p => (p.1,p.2.1)
    let F : X × (W × V) → X × V := fun p => (p.1,p.2.2)
    let L j := (Ω.restrict {p | S (G p) = j}).map F
    (∑ j, L j (bad j ×ˢ univ)) = (Ω.map G) {p | p.1 ∈ bad (S p)} := by
  dsimp only
  let G : X × (W × V) → X × W := fun p => (p.1,p.2.1)
  let F : X × (W × V) → X × V := fun p => (p.1,p.2.2)
  let B j : Set (X × W) := {p | p.1 ∈ bad j ∧ S p = j}
  have hG : Measurable G := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hB (j : I) : MeasurableSet (B j) :=
    ((hbad j).preimage measurable_fst).inter (hS (measurableSet_singleton j))
  have hDisj : Pairwise fun i j : I => Disjoint (B i) (B j) := by
    intro i j hne
    apply Set.disjoint_left.2
    intro p hpi hpj
    exact hne (hpi.2.symm.trans hpj.2)
  have hBUnion : ⋃ j, B j = {p | p.1 ∈ bad (S p)} := by
    ext p
    constructor
    · rintro hp
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
      change p.1 ∈ bad j ∧ S p = j at hj
      change p.1 ∈ bad (S p)
      rw [hj.2]
      exact hj.1
    · intro hp
      exact Set.mem_iUnion.mpr ⟨S p,hp,rfl⟩
  have he (j : I) : ((Ω.restrict {p | S (G p) = j}).map F) (bad j ×ˢ (univ : Set V)) =
      (Ω.map G) (B j) := by
    rw [Measure.map_apply hF ((hbad j).prod MeasurableSet.univ),
      Measure.map_apply hG (hB j),
      Measure.restrict_apply (((hbad j).prod MeasurableSet.univ).preimage hF)]
    congr 1
    ext p
    change (p.1 ∈ bad j ∧ p.2.2 ∈ univ) ∧ S (G p) = j ↔ p.1 ∈ bad j ∧ S (G p) = j
    simp
  calc
    _ = ∑ j, (Ω.map G) (B j) := Finset.sum_congr rfl (fun j _ => he j)
    _ = (Ω.map G) (⋃ j, B j) := by rw [measure_iUnion hDisj hB, tsum_fintype]
    _ = _ := by rw [hBUnion]

/-- Before selecting a level, dominate the single bad start/probe event by
the nominal channel times the independent selector seed. This books
Frobenius-threshold failures at the chosen level only once. -/
theorem analyticPanel_sum_selected_bad_le_preSelector_nominal
    {ι : Type} [Fintype ι] {N J : ℕ} {W V A : Type}
    [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (D : State N (EuclideanSpace ℝ ι) × (W × V) → Draw J A)
    (pad : Draw J A) (hD : Measurable D)
    (S : State N (EuclideanSpace ℝ ι) × W → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N)
    (bad : Level J → Set (EuclideanSpace ℝ ι)) (hbad : ∀ j, MeasurableSet (bad j)) :
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let Vj (j : Level J) := ((rawVisitLaw D pad P T n s).restrict
      {v : (EuclideanSpace ℝ ι) × (W × V) | S ((s,v.1),v.2.1) = j}).map (fun v => (v.1,v.2.2))
    (∑ j, Vj j ((bad j) ×ˢ univ)) ≤
      ((Channel.outputLaw prior (uniformClock a b s)).prod μ)
        {p | p.1 ∈ bad (S ((s,p.1),p.2))} := by
  dsimp only
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let Q := Channel.outputLaw prior (uniformClock a b s)
  let G : (EuclideanSpace ℝ ι) × (W × V) → (EuclideanSpace ℝ ι) × W :=
    fun p => (p.1,p.2.1)
  let Sₛ : (EuclideanSpace ℝ ι) × W → Level J := fun p => S ((s,p.1),p.2)
  have hSₛ : Measurable Sₛ :=
    hS.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := measurable_id.prodMap measurable_fst
  have hMap : (rawVisitLaw D pad P T n s).map G ≤ Q.prod μ := by
    have h := analyticPanel_rawVisit_le_channel_prod prior hC hm heta hab hN D pad hD T
      (μ.prod ν) (freshCuts_infinitePi (μ.prod ν)) n s hs
    refine (Measure.map_mono h hG).trans ?_
    apply le_of_eq
    change (Q.prod (μ.prod ν)).map (Prod.map id Prod.fst) = Q.prod μ
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      (show (μ.prod ν).map Prod.fst = μ from Measure.fst_prod)]
  calc
    _ = ((rawVisitLaw D pad P T n s).map G) {p | p.1 ∈ bad (Sₛ p)} :=
      sum_selected_start_bad_eq_preSelector _ Sₛ hSₛ bad hbad
    _ ≤ _ := Measure.le_iff'.1 hMap _

end SqrtDiffusion.NovemberGridPadding.SinglePath
