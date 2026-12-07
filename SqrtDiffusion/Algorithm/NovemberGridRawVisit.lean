import SqrtDiffusion.Algorithm.NovemberGridNominalVisit
import SqrtDiffusion.Algorithm.NovemberGridGaussianSelector

/-! The raw tape is fresh at a realized visit before reading the selector or
predictor. This law is unnormalized; it does not assert freshness after
conditioning on a test of the same raw tape. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u}
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def arrivedAt (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (i : ℕ) (s : Site N) : Set (Sample N Z Ξ) :=
  {v | siteRun D pad v i = s}

theorem measurableSet_arrivedAt (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hD : Measurable D) (i : ℕ) (s : Site N) :
    MeasurableSet (arrivedAt D pad i s) :=
  (measurableSet_singleton s).preimage (measurable_siteRun D pad hD i)

def rawVisitLaw (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ)) (n : ℕ) (s : Site N) :
    Measure (Z × Ξ) :=
  Measure.sum fun i : Fin n =>
    (((P.prod T).restrict (arrivedAt D pad i.val s)).map (fun v => (v.1 s,v.2 i.val)))

theorem rawVisit_one_round (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hD : Measurable D) (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (i : ℕ) (s : Site N) :
    (((P.prod T).restrict (arrivedAt D pad i s)).map (fun v => (v.1 s,v.2 i))) =
      (((P.prod T).restrict (arrivedAt D pad i s)).map (fun v => v.1 s)).prod τ := by
  apply Measure.ext_of_lintegral
  intro g hg
  let B := arrivedAt D pad i s
  have hB : MeasurableSet B := measurableSet_arrivedAt D pad hD i s
  have hz : Measurable (fun v : Sample N Z Ξ => v.1 s) :=
    (measurable_pi_apply s).comp measurable_fst
  have ht : Measurable (fun v : Sample N Z Ξ => v.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  let f : Sample N Z Ξ × Ξ → ℝ≥0∞ :=
    fun q => B.indicator (fun v => g (v.1 s,q.2)) q.1
  have hf : Measurable f := by
    exact (hg.comp ((hz.comp measurable_fst).prodMk measurable_snd)).indicator (hB.preimage measurable_fst)
  have hf1 : Measurable (fun v : Sample N Z Ξ => f (v,v.2 i)) :=
    hf.comp (measurable_id.prodMk ht)
  have hf2 : Measurable (fun v : Sample N Z Ξ => ∫⁻ w,f (v,w) ∂τ) :=
    hf.lintegral_prod_right'
  have hfresh (x : Path N Z) :
      (∫⁻ ξ,f ((x,ξ),ξ i) ∂T) = ∫⁻ ξ,∫⁻ w,f ((x,ξ),w) ∂τ ∂T := by
    refine lintegral_fresh_cut T τ hT i (fun q : (ℕ → Ξ) × Ξ => f ((x,q.1),q.2)) ?_ ?_
    · exact hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    · intro ξ ξ' w h
      have he := siteRun_tape_causal D pad x ξ ξ' i h
      simp only [f, B, arrivedAt, indicator, mem_ofPred_eq, he]
  have hcomm (v : Sample N Z Ξ) :
      (∫⁻ w, f (v,w) ∂τ) =
        B.indicator (fun v => ∫⁻ w,g (v.1 s,w) ∂τ) v := by
    by_cases hv : v ∈ B <;> simp [f, hv]
  rw [lintegral_map hg (hz.prodMk ht), lintegral_prod _ hg.aemeasurable,
    lintegral_map hg.lintegral_prod_right' hz]
  change (∫⁻ v in B,g (v.1 s,v.2 i) ∂P.prod T) =
      ∫⁻ v in B, ∫⁻ w,g (v.1 s,w) ∂τ ∂P.prod T
  rw [← lintegral_indicator hB, ← lintegral_indicator hB]
  change (∫⁻ v,f (v,v.2 i) ∂P.prod T) =
    ∫⁻ v,B.indicator (fun v => ∫⁻ w,g (v.1 s,w) ∂τ) v ∂P.prod T
  calc
    _ = ∫⁻ v,∫⁻ w, f (v,w) ∂τ ∂P.prod T := by
      rw [lintegral_prod _ hf1.aemeasurable, lintegral_prod _ hf2.aemeasurable]
      exact lintegral_congr hfresh
    _ = _ := lintegral_congr hcomm

/-- Disjoint live visits allow summing the deterministic-round freshness
identities without a multiplicity loss or a normalization by visit probability. -/
theorem rawVisit_eq_prod (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hD : Measurable D) (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (n : ℕ) (s : Site N) (hs : s.val < N) :
    rawVisitLaw D pad P T n s = (liveStart D pad P T n s).prod τ := by
  have hu : liveArrival D pad n s = ⋃ i : Fin n, arrivedAt D pad i.val s := by
    ext v
    simp only [liveArrival, arrivedAt, mem_ofPred_eq, hs, and_true, mem_iUnion]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩⟩
  have hd : Pairwise (fun i k : Fin n => Disjoint (arrivedAt D pad i.val s) (arrivedAt D pad k.val s)) := by
    intro i k hne
    apply Set.disjoint_left.2
    intro v hi hk
    exact hne (Fin.ext (live_siteRun_unique D pad v hs hi hk))
  have hm := fun i : Fin n => measurableSet_arrivedAt D pad hD i.val s
  have hz : Measurable (fun v : Sample N Z Ξ => v.1 s) :=
    (measurable_pi_apply s).comp measurable_fst
  rw [liveStart, hu, Measure.restrict_iUnion hd hm, Measure.map_sum hz.aemeasurable,
    Measure.prod_sum_left]
  unfold rawVisitLaw
  congr 1
  ext i : 1
  exact rawVisit_one_round D pad hD P T τ hT i.val s

/-- On an actual analytic comparison path the raw tape law is dominated by
the corresponding channel marginal times the seed law. This is the receiver
for pre-selector Gaussian probe estimates. -/
theorem analyticPanel_rawVisit_le_channel_prod {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (D : State N (EuclideanSpace ℝ ι) × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (n : ℕ) (s : Site N) (hs : s.val < N) :
    rawVisitLaw D pad (analyticPanelGridLaw prior hC hm heta hab N) T n s ≤
      (Channel.outputLaw prior (uniformClock a b s)).prod τ := by
  rw [rawVisit_eq_prod D pad hD _ T τ hT n s hs]
  refine Measure.prod_mono ?_ le_rfl
  exact (liveStart_le_gridMarginal D pad _ T n s).trans
    (le_of_eq (analyticPanelGrid_marginal prior hC hm heta hab hN s))

/-- A gate that only sees the selector seed preserves the fresh predictor
seed. No analogous product claim follows for a predictor gate. -/
theorem selectorGate_keeps_predSeed {W V : Type u} [MeasurableSpace W] [MeasurableSpace V]
    (M : Measure Z) [IsFiniteMeasure M] (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (S : State N Z × W → Level J) (hS : Measurable S) (s : Site N) (j : Level J) :
    ((M.prod (μ.prod ν)).restrict
      {p : Z × (W × V) | S ((s,p.1),p.2.1) = j}).map (fun p => (p.1,p.2.2)) =
      (selectedStart M (seededReadout μ S hS) s j).prod ν := by
  let B : Set (Z × W) := {p | S ((s,p.1),p.2) = j}
  let F : Z × W → Z × Level J := fun p => (p.1,S ((s,p.1),p.2))
  have hF : Measurable F := measurable_fst.prodMk
    (hS.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hB : MeasurableSet B := hF (measurable_snd (measurableSet_singleton j))
  have hcond (z : Z) : Measurable (fun w => S ((s,z),w)) :=
    hS.comp (measurable_const.prodMk measurable_id)
  have hseed :
      (M.prod μ).map F = M ⊗ₘ (seededReadout μ S hS).comap (fun z => (s,z)) measurable_prodMk_left := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hF, lintegral_prod (fun p => g (F p)) (hg.comp hF).aemeasurable, Measure.lintegral_compProd hg]
    apply lintegral_congr
    intro z
    rw [Kernel.comap_apply, seededReadout_apply]
    have hgz : Measurable (fun b : Level J => g (z,b)) := hg.comp measurable_prodMk_left
    exact (lintegral_map hgz (hcond z)).symm
  have hthin : selectedStart M (seededReadout μ S hS) s j =
      ((M.prod μ).restrict B).map Prod.fst := by
    rw [selectedStart_eq_restrict_selector, ← hseed,
      Measure.restrict_map hF (measurable_snd (measurableSet_singleton j)),
      Measure.map_map measurable_fst hF]
    rfl
  let e : (Z × W) × V ≃ᵐ Z × (W × V) := MeasurableEquiv.prodAssoc
  have he : e ⁻¹' {p : Z × (W × V) | S ((s,p.1),p.2.1) = j} = B ×ˢ univ := by
    ext p
    change S ((s,p.1.1),p.1.2) = j ↔ p.1 ∈ B ∧ p.2 ∈ univ
    simp [B]
  have ht : MeasurableSet {p : Z × (W × V) | S ((s,p.1),p.2.1) = j} :=
    hB.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hp : Measurable (fun p : Z × (W × V) => (p.1,p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [← Measure.prodAssoc_prod, Measure.restrict_map e.measurable ht, he,
    ← Measure.restrict_prod_eq_prod_univ,
    Measure.map_map hp e.measurable, hthin]
  have hproj : (fun p : Z × (W × V) => (p.1,p.2.2)) ∘ e = Prod.map Prod.fst id := by
    funext p
    rcases p with ⟨⟨z,w⟩,v⟩
    rfl
  rw [hproj]
  simpa only [Measure.map_id] using
    (Measure.map_prod_map ((M.prod μ).restrict B) ν measurable_fst measurable_id).symm

/-- Apply the independent selector gate to actual visits, not to a newly
restarted diffusion at the site. The right-hand side retains its visit mass. -/
theorem rawVisit_selected_predSeed {W V : Type u} [MeasurableSpace W] [MeasurableSpace V]
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (D : State N Z × (W × V) → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (S : State N Z × W → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J) :
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    ((rawVisitLaw D pad P T n s).restrict
      {p : Z × (W × V) | S ((s,p.1),p.2.1) = j}).map (fun p => (p.1,p.2.2)) =
      (selectedStart (liveStart D pad P T n s) (seededReadout μ S hS) s j).prod ν := by
  dsimp only
  rw [rawVisit_eq_prod D pad hD P _ (μ.prod ν) (freshCuts_infinitePi (μ.prod ν)) n s hs]
  have : IsFiniteMeasure (liveStart D pad P (Measure.infinitePi (fun _ : ℕ => μ.prod ν)) n s) :=
    isFiniteMeasure_of_le _ (liveStart_le_gridMarginal D pad P _ n s)
  exact selectorGate_keeps_predSeed _ μ ν S hS s j

/-- The actual Gaussian probe bank at a visit, before conditioning on the
selected level, is dominated by exact channel state times independent probes. -/
theorem analyticPanel_preSelectorBank_le_channel_prod {ι V : Type u}
    [Fintype ι] [MeasurableSpace V] {q : ℕ}
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (D : State N (EuclideanSpace ℝ ι) × ((Fin q → EuclideanSpace ℝ ι) × V) → Draw J A)
    (pad : Draw J A) (hD : Measurable D) (n : ℕ) (s : Site N) (hs : s.val < N) :
    let μ := GaussianSelector.probeLaw (ι := ι) q
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    (rawVisitLaw D pad (analyticPanelGridLaw prior hC hm heta hab N) T n s).map
      (Prod.map id Prod.fst) ≤ (Channel.outputLaw prior (uniformClock a b s)).prod μ := by
  dsimp only
  let μ := GaussianSelector.probeLaw (ι := ι) q
  let L := Channel.outputLaw prior (uniformClock a b s)
  have h := analyticPanel_rawVisit_le_channel_prod prior hC hm heta hab hN D pad hD _
    (μ.prod ν) (freshCuts_infinitePi (μ.prod ν)) n s hs
  refine (Measure.map_mono h (measurable_id.prodMap measurable_fst)).trans ?_
  apply le_of_eq
  change (L.prod (μ.prod ν)).map (Prod.map id Prod.fst) = L.prod μ
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, (show (μ.prod ν).map Prod.fst = μ from Measure.fst_prod)]

end SqrtDiffusion.NovemberGridPadding.SinglePath
