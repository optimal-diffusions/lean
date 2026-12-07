import SqrtDiffusion.Algorithm.Execution.CoarseAcceptedObservation

/-! # CP14 accuracy attached to the original retained auxiliary position -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h eps L : ℝ) (z : EuclideanSpace ℝ ι)

omit prior s h eps L z [Fintype ι] in
theorem coarseAuxSlot_round_mem (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a) :
    ∃ rr ∈ coarsePicardRecords r, a ∈ rr.2.2 := by
  have hr : coarseAuxReach k l r := (List.getElem?_eq_some_iff.mp ha).1
  have hk := coarseAuxReach_row k l r hr
  let rr := (coarsePicardRecords r)[k]'hk
  refine ⟨rr, List.getElem_mem hk, ?_⟩
  have he : coarseAuxRecords k r = rr.2.2 := by
    simp only [coarseAuxRecords, List.getElem?_eq_getElem hk, Option.getD_some, rr]
  rw [he] at ha
  exact List.mem_of_getElem? ha

omit prior L in
theorem coarseAuxSlot_observation_mem (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a) :
    coarseAuxJointObservation s h eps a ∈ coarseJointObservations s h eps z r.2.1 := by
  obtain ⟨rr, hrr, har⟩ := coarseAuxSlot_round_mem k l r ha
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨rr, hrr, List.mem_map.mpr ⟨a,har,rfl⟩⟩

theorem coarseAuxSlot_jointGood (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a)
    (hg : observedJointCount prior z (coarseJointObservations s h eps z r.2.1) = 0) :
    ¬ObservedMomentJointBad prior z (coarseAuxJointObservation s h eps a) :=
  (observedJointCount_eq_zero_iff prior z _).mp hg _ (coarseAuxSlot_observation_mem s h eps z k l r ha)

/-- A rejected full run still certifies each individually accepted slot on joint accuracy. -/
theorem coarseAuxSlot_of_zeroJoint (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a)
    (hg : observedJointCount prior z (coarseJointObservations s h eps z r.2.1) = 0)
    (haccept : a.2.2.2.momentStatistic ≤ L) : CoarseAuxCertifiedSlot prior s h eps L z k l r :=
  ⟨a, ha, haccept, coarseAuxSlot_jointGood prior s h eps z k l r ha hg⟩

theorem coarseAuxSlot_failure_contained (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a)
    (heps : 0<eps) (hepsL : eps≤L) (haccept : a.2.2.2.momentStatistic ≤ L)
    (hfail : ¬MomentCertificates prior s (Real.exp (3*h)) eps L z a.2.1 a.2.2.2) :
    0 < observedJointCount prior z (coarseJointObservations s h eps z r.2.1) := by
  apply (observedJointCount_pos_iff prior z _).mpr
  refine ⟨_, coarseAuxSlot_observation_mem s h eps z k l r ha, ?_⟩
  exact momentCertificates_failure_jointBad prior s (Real.exp (3*h)) eps L z a.2.1 a.2.2.2 heps hepsL haccept hfail

end SqrtDiffusion.Algorithm.Execution
