import SqrtDiffusion.Algorithm.DigestionNativeHistoryCharges

/-! A proof-only restriction to admissible selected addresses. It costs
exactly zero on the same sampled history, not a separate error event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J q : ℕ}
attribute [local instance] Classical.propDecidable

def closeGoodAdmissible (Good : Site N → Level J → Set (VisitLabels d))
    (i : Site N) (j : Level J) : Set (VisitLabels d) :=
  if admissible i j then Good i j else ∅

theorem measurableSet_closeGoodAdmissible (Good : Site N → Level J → Set (VisitLabels d))
    (hg : ∀ i j,MeasurableSet (Good i j)) (i : Site N) (j : Level J) :
    MeasurableSet (closeGoodAdmissible Good i j) := by
  unfold closeGoodAdmissible
  split
  · exact hg _ _
  · exact MeasurableSet.empty

theorem mem_closeGoodAdmissible {Good : Site N → Level J → Set (VisitLabels d)}
    {i : Site N} {j : Level J} {v : VisitLabels d} (h : v ∈ closeGoodAdmissible Good i j) :
    admissible i j ∧ v ∈ Good i j := by
  unfold closeGoodAdmissible at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact False.elim h

private theorem rawBadRow_close_admissible (c : ProgramConfig)
    (score : ℝ → V[d] → V[d]) (Good : Site N → Level J → Set (VisitLabels d))
    (s : Site N) (hLive : s.val < N) :
    rawBadRow (c.draw (q := q) score) (closeGoodAdmissible Good) s =
      rawBadRow (c.draw (q := q) score) Good s := by
  ext ⟨z,w⟩
  have ha : admissible s ((c.draw (J := J) (d := d) (q := q) score ((s,z),w)).1) := by
    rw [c.draw_eq_seededRound]
    change admissible s (c.nativeSelector (J := J) score ((s,z),w.1))
    exact fixedSelector_admissible (uniformClock c.a c.b) (c.hf N) c.precision c.sigma
      (Function.uncurry (Oracle.normalizedField score)) (s,z) w.1 hLive
  simp only [rawBadRow,Set.mem_ofPred_eq,closeGoodAdmissible,ite_eq_left ha]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1150000 in
theorem ProgramConfig.nativeHistory_badCount_close_admissible (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ c.eta)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (good : Site N → Level J → Set (VisitLabels d)) (hg : ∀ s j,MeasurableSet (good s j)) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hD hMom hη hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal base) m
    (∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood (closeGoodAdmissible good) i)
      (recordedAugmentation i m i.isLt w) ∂exactHistory) =
    (∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood good i)
      (recordedAugmentation i m i.isLt w) ∂exactHistory) := by
  intro B R S P m base exactRows exactHistory
  rw [(c.nativeHistoryCharges_eq_sharedTape hab hN score hs J q pad prior hD hη hMom good hg).1,
      (c.nativeHistoryCharges_eq_sharedTape hab hN score hs J q pad prior hD hη hMom
        (closeGoodAdmissible good) (measurableSet_closeGoodAdmissible good hg)).1]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.val < N
  · simp only [ite_eq_left hs,rawBadRow_close_admissible c score good s hs]
  · simp only [ite_eq_right hs]

end SqrtDiffusion.Algorithm.Digestion
