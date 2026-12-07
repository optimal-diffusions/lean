import SqrtDiffusion.Algorithm.Execution.RetainedMomentCertificates
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryHistory

/-! # Accepted and jointly good original auxiliary slots

Selection uses the optional original list entry. Missing slots never satisfy the
predicate, and numerically equal entries at different positions remain distinct. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped Classical
/-- Measurable original optional slot selection, with no fallback observation. -/
theorem measurable_finiteList_param_slot {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Y × X → Prop) (hP : Measurable P) (n : ℕ) :
    Measurable (fun q : Y × List X => ∃ a, q.2[n]? = some a ∧ P (q.1,a)) := by
  let f : Y × X → ℕ := fun q => if P q then 1 else 0
  have hf : Measurable f := measurable_const.ite hP.setOf measurable_const
  have ht : Measurable (fun q : Y × List X => (q.1, (q.2.drop n).take 1)) :=
    measurable_fst.prodMk ((measurable_finiteList_take 1).comp ((measurable_finiteList_drop n).comp measurable_snd))
  have hs : Measurable (fun q : Y × List X => (((q.2.drop n).take 1).map (fun a => f (q.1,a))).sum) :=
    (measurable_finiteList_param_sum f hf).comp ht
  apply measurable_to_prop
  simp only [Set.preimage_singleton_true]
  have he : {q : Y × List X | ∃ a, q.2[n]? = some a ∧ P (q.1,a)} =
      {q | 0 < (((q.2.drop n).take 1).map (fun a => f (q.1,a))).sum} := by
    ext q
    simp only [List.take_one, List.head?_drop]
    cases he : q.2[n]? with
    | none => simp [he]
    | some a => by_cases hp : P (q.1,a) <;> simp [he, f, hp]
  rw [he]
  exact hs (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 0<n})

variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h eps L : ℝ) (z : EuclideanSpace ℝ ι)

def CoarseAuxAcceptedGood (a : CoarseAuxRecord J ι) : Prop :=
  a.2.2.2.momentStatistic ≤ L ∧ ¬ObservedMomentJointBad prior z (coarseAuxJointObservation s h eps a)

def CoarseAuxCertifiedSlot (k l : ℕ) (r : CoarseEulerRecord H J ι) : Prop :=
  ∃ a, (coarseAuxRecords k r)[l]? = some a ∧ CoarseAuxAcceptedGood prior s h eps L z a

theorem coarseAuxCertifiedSlot_reach (k l : ℕ) (r : CoarseEulerRecord H J ι)
    (hr : CoarseAuxCertifiedSlot prior s h eps L z k l r) : coarseAuxReach k l r := by
  obtain ⟨a, ha, _⟩ := hr
  exact (List.getElem?_eq_some_iff.mp ha).1

theorem coarseAuxCertifiedSlot_iff (k l : ℕ) (r : CoarseEulerRecord H J ι)
    {a : CoarseAuxRecord J ι} (ha : (coarseAuxRecords k r)[l]? = some a) :
    CoarseAuxCertifiedSlot prior s h eps L z k l r ↔ CoarseAuxAcceptedGood prior s h eps L z a := by
  simp [CoarseAuxCertifiedSlot, ha]

theorem coarseAuxCertifiedSlot_absent (k l : ℕ) (r : CoarseEulerRecord H J ι)
    (hr : ¬coarseAuxReach k l r) : ¬CoarseAuxCertifiedSlot prior s h eps L z k l r :=
  fun hc => hr (coarseAuxCertifiedSlot_reach prior s h eps L z k l r hc)

theorem coarseAuxAcceptedGood_certificates (a : CoarseAuxRecord J ι)
    (heps : 0<eps) (hepsL : eps≤L) (ha : CoarseAuxAcceptedGood prior s h eps L z a) :
    MomentCertificates prior s (Real.exp (3*h)) eps L z a.2.1 a.2.2.2 :=
  momentCertificates_of_accepted_jointGood prior s (Real.exp (3*h)) eps L z a.2.1 a.2.2.2 heps hepsL ha.2 ha.1

theorem coarseAuxAcceptedGood_covariance (a : CoarseAuxRecord J ι)
    (heps : 0<eps) (hepsL : eps≤L) (ha : CoarseAuxAcceptedGood prior s h eps L z a) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+3*h) a.2.1)) ≤
      3*Real.exp (6*h)*L := by
  have hc := momentCertificates_covariance prior s (Real.exp (3*h)) eps L z a.2.1 a.2.2.2
    (Real.exp_pos _) (coarseAuxAcceptedGood_certificates prior s h eps L z a heps hepsL ha)
  rw [Real.log_exp] at hc
  have he : Real.exp (6*h) = Real.exp (3*h)^2 := by
    rw [show 6*h = (2:ℕ)*(3*h) by push_cast; ring, Real.exp_nat_mul]
  simpa only [he] using hc

section Measurable
variable [MeasurableSpace H]
omit z in
theorem measurable_coarseAuxAcceptedGood :
    Measurable (fun q : EuclideanSpace ℝ ι × CoarseAuxRecord J ι => CoarseAuxAcceptedGood prior s h eps L q.1 q.2) := by
  apply measurable_to_prop
  simp only [Set.preimage_singleton_true, CoarseAuxAcceptedGood]
  exact (measurableSet_le (measurable_momentStatistic.comp measurable_snd.snd.snd.snd) measurable_const).inter
    (((measurable_observedMomentJointBad prior).comp
      (measurable_fst.prodMk ((measurable_coarseAuxJointObservation s h eps).comp measurable_snd))).setOf.compl)

omit z in
theorem measurable_coarseAuxCertifiedSlot (k l : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι =>
      CoarseAuxCertifiedSlot prior s h eps L q.1 k l q.2) := by
  exact (measurable_finiteList_param_slot
    (fun q : EuclideanSpace ℝ ι × CoarseAuxRecord J ι => CoarseAuxAcceptedGood prior s h eps L q.1 q.2)
    (measurable_coarseAuxAcceptedGood prior s h eps L) l).comp
      (measurable_fst.prodMk ((measurable_coarseAuxRecords k).comp measurable_snd))
end Measurable

end SqrtDiffusion.Algorithm.Execution
