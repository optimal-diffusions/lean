import SqrtDiffusion.CurrentUpper.SiteIndexedFresh

/-! Site-indexed independent arrays and chronological fresh arrays give the
same complete finite history, conditionally on the entire state path. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)

def frozenHistoryAdvance (x : Path N Z) (i : ℕ) (p : History N J Z A i × Ξ) : History N J Z A (i+1) :=
  let draw:=effective D pad (stateAt i p.1,p.2)
  recordedAppend i (p.1,(draw,readState x (nextSite (stateAt i p.1).1 draw.1)))

include hD in
theorem measurable_frozenHistoryAdvance (x : Path N Z) (i : ℕ) :
    Measurable (frozenHistoryAdvance D pad x i) := by
  have hd : Measurable (fun p : History N J Z A i × Ξ => effective D pad (stateAt i p.1,p.2)):=
    (measurable_effective D pad hD).comp (((measurable_stateAt i).comp measurable_fst).prodMk measurable_snd)
  have hs : Measurable (fun p : History N J Z A i × Ξ => nextSite (stateAt i p.1).1
      (effective D pad (stateAt i p.1,p.2)).1):=
    (measurable_of_finite (fun p : Site N × Level J => nextSite p.1 p.2)).comp
      (((measurable_fst.comp (measurable_stateAt i)).comp measurable_fst).prodMk (measurable_fst.comp hd))
  exact (recordedAppend i).measurable.comp (measurable_fst.prodMk
    (hd.prodMk ((measurable_of_finite (readState x)).comp hs)))

omit [MeasurableSpace Ξ] in
theorem frozenHistoryAdvance_site (x : Path N Z) (ξ : ℕ → Ξ) (i : ℕ) :
    frozenHistoryAdvance D pad x i
      (siteIndexedRecorded D pad (x,ξ) i,ξ (siteIndexedRun D pad (x,ξ) i).val)=
      siteIndexedRecorded D pad (x,ξ) (i+1) := by
  unfold frozenHistoryAdvance
  rw [siteIndexed_stateAt]
  rfl

omit [MeasurableSpace Ξ] in
theorem frozenHistoryAdvance_round (x : Path N Z) (ξ : ℕ → Ξ) (i : ℕ) :
    frozenHistoryAdvance D pad x i (recorded D pad (x,ξ) i,ξ i)=recorded D pad (x,ξ) (i+1) := by
  unfold frozenHistoryAdvance
  rw [stateAt_recorded]
  rfl

include hD in
theorem siteIndexed_history_lintegral (T : Measure (ℕ → Ξ)) (τ : Measure Ξ)
    [IsProbabilityMeasure τ] (hT : FreshCuts T τ) (x : Path N Z) (i : ℕ)
    (G : History N J Z A i → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ξ,G (siteIndexedRecorded D pad (x,ξ) i) ∂T)=∫⁻ ξ,G (recorded D pad (x,ξ) i) ∂T := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let F : History N J Z A i × Ξ → ℝ≥0∞:=G ∘ frozenHistoryAdvance D pad x i
    have hF : Measurable F:=hG.comp (measurable_frozenHistoryAdvance D pad hD x i)
    have hround : (∫⁻ ξ,F (recorded D pad (x,ξ) i,ξ i) ∂T)=
        ∫⁻ ξ,∫⁻ w,F (recorded D pad (x,ξ) i,w) ∂τ ∂T:=by
      apply lintegral_fresh_cut T τ hT i
        (fun p : (ℕ → Ξ) × Ξ => F (recorded D pad (x,p.1) i,p.2))
        (hF.comp ((((measurable_recorded D pad hD i).comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd))
      intro ξ ξ' w hξ
      rw [recorded_tape_causal D pad x ξ ξ' i hξ]
    calc
      _=∫⁻ ξ,F (siteIndexedRecorded D pad (x,ξ) i,ξ (siteIndexedRun D pad (x,ξ) i).val) ∂T:=
        lintegral_congr fun ξ => congrArg G (frozenHistoryAdvance_site D pad x ξ i).symm
      _=∫⁻ ξ,∫⁻ w,F (siteIndexedRecorded D pad (x,ξ) i,w) ∂τ ∂T:=
        siteIndexed_lintegral_fresh D pad hD T τ hT x i F hF
      _=∫⁻ ξ,∫⁻ w,F (recorded D pad (x,ξ) i,w) ∂τ ∂T:=ih _ hF.lintegral_prod_right'
      _=∫⁻ ξ,F (recorded D pad (x,ξ) i,ξ i) ∂T:=hround.symm
      _=∫⁻ ξ,G (recorded D pad (x,ξ) (i+1)) ∂T:=
        lintegral_congr fun ξ => congrArg G (frozenHistoryAdvance_round D pad x ξ i)

include hD in
theorem siteIndexed_history_law (T : Measure (ℕ → Ξ)) (τ : Measure Ξ)
    [IsProbabilityMeasure τ] (hT : FreshCuts T τ) (x : Path N Z) (i : ℕ) :
    T.map (fun ξ => siteIndexedRecorded D pad (x,ξ) i)=T.map (fun ξ => recorded D pad (x,ξ) i) := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hs : Measurable (fun ξ : ℕ → Ξ => siteIndexedRecorded D pad (x,ξ) i):=
    (measurable_siteIndexedRecorded D pad hD i).comp measurable_prodMk_left
  have hr : Measurable (fun ξ : ℕ → Ξ => recorded D pad (x,ξ) i):=
    (measurable_recorded D pad hD i).comp measurable_prodMk_left
  rw [lintegral_map hG hs,lintegral_map hG hr]
  exact siteIndexed_history_lintegral D pad hD T τ hT x i G hG

end SqrtDiffusion.CurrentUpper
