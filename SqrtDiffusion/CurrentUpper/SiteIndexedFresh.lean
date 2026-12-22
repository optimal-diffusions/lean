import SqrtDiffusion.CurrentUpper.SiteIndexedHistory

/-! A fresh independent array can be read at the current deterministic site.
The entire preceding history uses only strictly earlier site arrays. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal BigOperators
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)

include hD in
theorem siteIndexed_lintegral_fresh (T : Measure (ℕ → Ξ)) (τ : Measure Ξ)
    [IsProbabilityMeasure τ] (hT : FreshCuts T τ) (x : Path N Z) (i : ℕ)
    (F : History N J Z A i × Ξ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ξ,F (siteIndexedRecorded D pad (x,ξ) i,ξ (siteIndexedRun D pad (x,ξ) i).val) ∂T)=
      ∫⁻ ξ,∫⁻ w,F (siteIndexedRecorded D pad (x,ξ) i,w) ∂τ ∂T := by
  classical
  let mask : Site N → (ℕ → Ξ) × Ξ → ℝ≥0∞:=fun a p =>
    if siteIndexedRun D pad (x,p.1) i=a then F (siteIndexedRecorded D pad (x,p.1) i,p.2) else 0
  have hr : Measurable (fun ξ : ℕ → Ξ => siteIndexedRun D pad (x,ξ) i):=
    (measurable_siteIndexedRun D pad hD i).comp measurable_prodMk_left
  have hh : Measurable (fun ξ : ℕ → Ξ => siteIndexedRecorded D pad (x,ξ) i):=
    (measurable_siteIndexedRecorded D pad hD i).comp measurable_prodMk_left
  have hm (a : Site N) : Measurable (mask a):=by
    apply Measurable.ite
    · exact ((measurableSet_singleton a).preimage (hr.comp measurable_fst))
    · exact hF.comp ((hh.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  have hfresh (a : Site N) :
      (∫⁻ ξ,mask a (ξ,ξ a.val) ∂T)=∫⁻ ξ,∫⁻ w,mask a (ξ,w) ∂τ ∂T:=by
    apply lintegral_fresh_cut T τ hT a.val (mask a) (hm a)
    intro ξ ξ' w hξ
    by_cases ha : siteIndexedRun D pad (x,ξ) i=a
    · have hp:=siteIndexed_prefix D pad x ξ ξ' a.val i hξ (by rw [ha])
      dsimp only [mask]
      rw [←hp.1,←hp.2]
    · have ha' : siteIndexedRun D pad (x,ξ') i≠a:=by
        intro ha'
        have hp:=siteIndexed_prefix D pad x ξ' ξ a.val i (fun k hk => (hξ k hk).symm) (by rw [ha'])
        exact ha (hp.1.symm.trans ha')
      simp only [mask,ha,ha',ite_false]
  calc
    _=∫⁻ ξ,∑ a : Site N,mask a (ξ,ξ a.val) ∂T:=by
      apply lintegral_congr
      intro ξ
      simp [mask]
    _=∑ a : Site N,∫⁻ ξ,mask a (ξ,ξ a.val) ∂T:=
      lintegral_finsetSum _ (fun a _ => (hm a).comp (measurable_id.prodMk (measurable_pi_apply a.val)))
    _=∑ a : Site N,∫⁻ ξ,∫⁻ w,mask a (ξ,w) ∂τ ∂T:=Finset.sum_congr rfl (fun a _ => hfresh a)
    _=∫⁻ ξ,∑ a : Site N,∫⁻ w,mask a (ξ,w) ∂τ ∂T:=
      (lintegral_finsetSum _ (fun a _ => (hm a).lintegral_prod_right')).symm
    _=∫⁻ ξ,∫⁻ w,∑ a : Site N,mask a (ξ,w) ∂τ ∂T:=by
      apply lintegral_congr
      intro ξ
      exact (lintegral_finsetSum _ (fun a _ => (hm a).comp measurable_prodMk_left)).symm
    _=∫⁻ ξ,∫⁻ w,F (siteIndexedRecorded D pad (x,ξ) i,w) ∂τ ∂T:=by
      apply lintegral_congr
      intro ξ
      apply lintegral_congr
      intro w
      simp [mask]

end SqrtDiffusion.CurrentUpper
