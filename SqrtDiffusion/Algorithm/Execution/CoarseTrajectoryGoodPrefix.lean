import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryKL
import SqrtDiffusion.Algorithm.Execution.NominalMomentEvent

/-! # The literal earlier-only good event on the complete coarse execution

Every earlier original slot is present, accepted and jointly accurate. Its genuine
nominal moment is attached to the retained raw base point. No current/later slot
or adaptive law assumption occurs. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Original ordinals, rather than distinct numerical points, index this event. -/
def CoarseTrajectoryGoodPrefix (s h eps L D : ℝ) (z : EuclideanSpace ℝ ι)
    (m : ℕ) (r : CoarseEulerRecord H J ι) : Prop :=
  r.2.1.1.isReady = true ∧
  observedJointCount prior z (coarsePrefixJointObservations s h eps z r.2.1.1) = 0 ∧
  PosteriorExpMoment prior s z (1/32) D ∧
  PosteriorExpMoment prior (s+3*h) (coarseTrajectoryEuler prior s h z) (1/32) D ∧
  ∀ k : Fin J, k.val<m → ∀ l : Fin (2*J^2),
    CoarseAuxCertifiedSlot prior s h eps L z k.val l.val r ∧
    PosteriorExpMoment prior (s+3*h) (coarseAuxBaseEvent k.val l.val r).1.point (1/32) D

variable {prior}
theorem CoarseTrajectoryGoodPrefix.mono {s h eps L D : ℝ} {z : EuclideanSpace ℝ ι}
    {m n : ℕ} {r : CoarseEulerRecord H J ι}
    (hg : CoarseTrajectoryGoodPrefix prior s h eps L D z m r) (hn : n≤m) :
    CoarseTrajectoryGoodPrefix prior s h eps L D z n r :=
  ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,fun k hk l => hg.2.2.2.2 k (hk.trans_le hn) l⟩

variable (prior)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
include hg

theorem coarseTrajectoryGoodPrefix_prefix (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (heps : 0<eps) (hepsL : eps≤L) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s (z w))) ≤ 12*L ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))) ≤ 12*L ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) (z w) (coarseTrajectoryEuler prior s h (z w))‖^2 ≤ 3*L ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w))) ≤ ENNReal.ofReal (2/b) := by
  have hr := hg.1
  have hgood := hg.2.1
  rw [coarseScoreRecord_prefix] at hr hgood
  exact coarseTrajectory_prefix_certificates prior s h eps L b d1 Cstar (z w) p h3 heps hepsL
    (g0 w) (g1 w) hr hgood

theorem coarseTrajectoryGoodPrefix_slot (k : Fin J) (hk : k.val<m) (l : Fin (2*J^2)) :
    CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w) :=
  (hg.2.2.2.2 k hk l).1

theorem coarseTrajectoryGoodPrefix_aux_moment (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    PosteriorExpMoment prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)) (1/32) (16*d1) := by
  have ha := hg.2.2.2.2 k hk (coarseAuxOrdinal J a)
  have hr := coarseAuxCertifiedSlot_reach prior s h eps L (z w) k.val (coarseAuxOrdinal J a).val _ ha.1
  have hm := ha.2
  rw [coarseAuxBaseEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs k
    (coarseAuxOrdinal J a) w hr, Equiv.symm_apply_apply] at hm
  exact hm

theorem coarseTrajectoryGoodPrefix_aux_certificates (heps : 0<eps) (hepsL : eps≤L)
    (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    MomentCertificates prior s (Real.exp (3*h)) eps L (z w)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a))
      (Tests.exactMomentTestRun prior s (Real.exp (3*h)) (z w)
        (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)) eps J (gs w k a)) := by
  have hc := coarseAuxCertifiedSlot_canonical_certificates prior hJ s h Cstar eps L (1/b)
    z g0 g1 gs k (coarseAuxOrdinal J a) w heps hepsL (hg.2.2.2.2 k hk (coarseAuxOrdinal J a)).1
  simpa only [Equiv.symm_apply_apply] using hc
end SqrtDiffusion.Algorithm.Execution
