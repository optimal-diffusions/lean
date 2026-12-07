import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPartial

/-! # Measurability of the literal accepted-prefix and genuine-moment event -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem measurable_coarseTrajectoryEuler (s h : ℝ) :
    Measurable (coarseTrajectoryEuler prior s h) := by
  unfold coarseTrajectoryEuler Tests.cachedEulerPoint
  have hm : Measurable (fun z : EuclideanSpace ℝ ι => Channel.posteriorMean prior s z) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  exact measurable_id.add ((measurable_const (a := Real.exp (3*h)-1)).smul hm)

theorem measurableSet_coarseTrajectoryMoment {X : Type*} [MeasurableSpace X]
    (u D : ℝ) (x : X → EuclideanSpace ℝ ι) (hx : Measurable x) :
    MeasurableSet {a | PosteriorExpMoment prior u (x a) (1/32) D} := by
  simpa only [NominalMomentBad, Set.preimage_ofPred_eq, Set.compl_ofPred, not_not] using
    (hx (measurableSet_nominalMomentBad_fixed prior u D)).compl

theorem measurableSet_coarseTrajectoryGoodPrefix (s h eps L D : ℝ) (m : ℕ) :
    MeasurableSet {q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι |
      CoarseTrajectoryGoodPrefix prior s h eps L D q.1 m q.2} := by
  have hr : MeasurableSet {q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι |
      q.2.2.1.1.isReady = true} :=
    (measurable_prefixIsReady.comp measurable_snd.snd.fst.fst).eq_const true |>.setOf
  have ho : Measurable (fun q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι =>
      coarsePrefixJointObservations s h eps q.1 q.2.2.1.1) :=
    (measurable_coarsePrefixJointObservations s h eps).comp
      (measurable_fst.prodMk measurable_snd.snd.fst.fst)
  have hj : MeasurableSet {q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι |
      observedJointCount prior q.1 (coarsePrefixJointObservations s h eps q.1 q.2.2.1.1) = 0} :=
    ((measurable_observedJointCount prior).comp (measurable_fst.prodMk ho)).eq_const 0 |>.setOf
  have hs := measurableSet_coarseTrajectoryMoment prior s D (fun q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι => q.1) measurable_fst
  have he := measurableSet_coarseTrajectoryMoment prior (s+3*h) D
    (fun q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι => coarseTrajectoryEuler prior s h q.1)
    ((measurable_coarseTrajectoryEuler prior s h).comp measurable_fst)
  have ha : MeasurableSet {q : EuclideanSpace ℝ ι × CoarseEulerRecord H J ι |
      ∀ k : Fin J, k.val<m → ∀ l : Fin (2*J^2),
        CoarseAuxCertifiedSlot prior s h eps L q.1 k.val l.val q.2 ∧
        PosteriorExpMoment prior (s+3*h) (coarseAuxBaseEvent k.val l.val q.2).1.point (1/32) D} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    apply MeasurableSet.iInter
    intro l
    exact (measurable_coarseAuxCertifiedSlot prior s h eps L k.val l.val).setOf.inter
      (measurableSet_coarseTrajectoryMoment prior (s+3*h) D _ ((measurable_coarseAuxBasePoint k.val l.val).comp measurable_snd))
  exact hr.inter (hj.inter (hs.inter (he.inter ha)))

/-- Full original record retention, with an arbitrary further history event. -/
def coarseTrajectoryRecordKeep (s h eps L D : ℝ) (z : H → EuclideanSpace ℝ ι)
    (m : ℕ) (A : Set H) : Set (CoarseEulerRecord H J ι) :=
  {r | r.1∈A ∧ CoarseTrajectoryGoodPrefix prior s h eps L D (z r.1) m r}

theorem measurableSet_coarseTrajectoryRecordKeep (s h eps L D : ℝ) (z : H → EuclideanSpace ℝ ι)
    (m : ℕ) (A : Set H) (hz : Measurable z) (hA : MeasurableSet A) :
    MeasurableSet (coarseTrajectoryRecordKeep (J:=J) prior s h eps L D z m A) :=
  (measurable_fst hA).inter (((hz.comp measurable_fst).prodMk measurable_id)
    (measurableSet_coarseTrajectoryGoodPrefix prior s h eps L D m))
end SqrtDiffusion.Algorithm.Execution
