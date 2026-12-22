import SqrtDiffusion.CurrentUpper.SiteIndexedHistory
import SqrtDiffusion.CurrentUpper.PermittedPartitions

/-! The literal first-terminal step count of the site-indexed physical comparison run. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

def siteVisitCount (v : Sample N Z Ξ) : ℕ :=
  Nat.find (show ∃k,siteIndexedRun D pad v k=terminal N from
    ⟨N,siteIndexed_terminal D pad v le_rfl⟩)

theorem siteVisitCount_terminal (v : Sample N Z Ξ) :
    siteIndexedRun D pad v (siteVisitCount D pad v)=terminal N := Nat.find_spec (p:=fun k => siteIndexedRun D pad v k=terminal N) _

theorem siteVisitCount_le_grid (v : Sample N Z Ξ) : siteVisitCount D pad v≤N :=
  Nat.find_min' _ (siteIndexed_terminal D pad v le_rfl)

theorem siteVisitCount_before (v : Sample N Z Ξ) {k : ℕ} (hk : k<siteVisitCount D pad v) :
    (siteIndexedRun D pad v k).val<N := by
  have hn : siteIndexedRun D pad v k≠terminal N := Nat.find_min _ hk
  have hb := (siteIndexedRun D pad v k).isLt
  by_contra h
  apply hn
  apply Fin.ext
  change (siteIndexedRun D pad v k).val=N
  omega

def siteVisitPartition (v : Sample N Z Ξ)
    (hAllowed : ∀ (x : State N Z) (ξ : Ξ),x.1.val<N → Allowed N J x.1.val (D (x,ξ)).1.val) :
    PermittedPartition N J (siteVisitCount D pad v) where
  start k := (siteIndexedRun D pad v k).val
  level k := (siteIndexedDraw D pad v (siteIndexedRun D pad v k)).1.val
  first := rfl
  last := congrArg Fin.val (siteVisitCount_terminal D pad v)
  allowed k hk := by
    have hb := siteVisitCount_before D pad v hk
    simp only [siteIndexedDraw,hb,ite_true]
    exact hAllowed _ _ hb
  next k hk := by
    have hb := siteVisitCount_before D pad v hk
    have ha := hAllowed (readState v.1 (siteIndexedRun D pad v k)) (v.2 (siteIndexedRun D pad v k).val) hb
    change (nextSite _ _).val=_
    rw [nextSite_admissible]
    · rfl
    · simpa only [siteIndexedDraw,hb,ite_true,admissible,lengthSlots,cells,readState] using ha.2

end SqrtDiffusion.CurrentUpper.Count
