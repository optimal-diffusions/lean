import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryReach
import SqrtDiffusion.Algorithm.Execution.CoarsePicardCanonical

/-! # Current partial-block KL and retained raw-row certificates

Own acceptance and joint accuracy are enough for a current slot. Its nominal
moment is not needed, and later rejection does not erase the certified row. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL



theorem coarseTrajectory_current_slot_kl (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (l : Fin (2*J^2))
    (hc : CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)) :
    klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h)
        (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l))) ≤ ENNReal.ofReal (4/b) := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have ha := coarseAuxCertifiedSlot_canonical_certificates prior hJ s h Cstar eps L (1/b) z g0 g1 gs k l w heps hepsL hc
  have ih := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k.val hk
  have hd := coarsePotentialPoint_displacement_le prior hJ s h (z w) Cstar b d1 L p h3 hC k.val ih k rfl ((coarseAuxOrdinal J).symm l)
  exact (coarseTrajectory_auxiliary_kl prior s h L b d1 Cstar (z w) _ p h3 hp.2.2.1 ha.2.2.1 hp.2.2.2 hd).2.2.2

/-- Reaching a later slot gives earlier acceptance; only that earlier array must be good. -/
theorem coarseTrajectory_partial_block_kl (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (i l : Fin (2*J^2)) (hil : i.val<l.val)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
    {a : CoarseAuxRecord J ι}
    (ha : (coarseAuxRecords k.val (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))[i.val]? = some a)
    (hgood : ¬ObservedMomentJointBad prior (z w) (coarseAuxJointObservation s h eps a)) :
    klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h)
        (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm i))) ≤ ENNReal.ofReal (4/b) :=
  coarseTrajectory_current_slot_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk i
    (coarseAux_earlier_jointGood_slot hJ s h Cstar eps L (1/b) z g0 g1 gs prior k i l w hil hr ha hgood)

/-- Actual full-record raw indices and nodal covariance survive any current rejection. -/
theorem coarseTrajectory_raw_row (hm : m<J) (i j : Fin J) :
    let r := coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w
    r.2.2[2+2*J+m*coarseRoundAllowance J+i.val*J+j.val]? =
      some (coarsePicardRawEvent m i j r) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (coarsePicardRawEvent m i j r).1.time
      (coarsePicardRawEvent m i j r).1.point)) ≤ 7584*L := by
  dsimp only
  have hr := coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hg hm
  constructor
  · rw [coarsePicardRow_raw_slot hJ s h Cstar eps L (1/b) (exactVarianceScore prior) z g0 g1 gs m w hr i j,
      coarsePicardRawEvent_actual hJ s h Cstar eps L (1/b) (exactVarianceScore prior) z g0 g1 gs m w hr i j]
  · rw [coarsePicardRawEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j,
      coarsePicardRawEvent_time prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j]
    exact coarseTrajectory_prefix_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm.le m le_rfl i
      (lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos i)).le j)
end SqrtDiffusion.Algorithm.Execution
