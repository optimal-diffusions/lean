import SqrtDiffusion.Algorithm.Execution.CoarseAcceptedPrefix

/-! # Certificates at the literal canonical old-array nominal point and raw base -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped Classical
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L ell : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (k : Fin J) (l : Fin (2*J^2)) (w : H)

theorem coarseAuxCertifiedSlot_canonical
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) ↔
      let a := (coarseAuxOrdinal J).symm l
      let x := coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)
      (Tests.exactMomentTestRun prior s (Real.exp (3*h)) (z w) x eps J (gs w k a)).momentStatistic ≤ L ∧
        gs w k a ∉ Tests.exactMomentJointBad prior s (Real.exp (3*h)) (z w) x eps J := by
  rw [coarseAuxCertifiedSlot_iff prior s h eps L (z w) k.val l.val _
    (coarseAuxRecord_canonical_slot prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr)]
  rfl

theorem coarseAuxCertifiedSlot_canonical_certificates (heps : 0<eps) (hepsL : eps≤L)
    (hc : CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    let a := (coarseAuxOrdinal J).symm l
    let x := coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)
    MomentCertificates prior s (Real.exp (3*h)) eps L (z w) x
      (Tests.exactMomentTestRun prior s (Real.exp (3*h)) (z w) x eps J (gs w k a)) := by
  have hr := coarseAuxCertifiedSlot_reach prior s h eps L (z w) k.val l.val _ hc
  have ha := (coarseAuxCertifiedSlot_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr).mp hc
  exact momentCertificates_of_accepted_jointGood prior s (Real.exp (3*h)) eps L (z w)
    (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l))
    (Tests.exactMomentTestRun prior s (Real.exp (3*h)) (z w)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)) eps J
        (gs w k ((coarseAuxOrdinal J).symm l))) heps hepsL ha.2 ha.1

theorem coarseAuxCertifiedSlot_covariance (heps : 0<eps) (hepsL : eps≤L)
    (hc : CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+3*h)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)))) ≤ 3*Real.exp (6*h)*L := by
  have hcert := coarseAuxCertifiedSlot_canonical_certificates prior hJ s h Cstar eps L ell z g0 g1 gs k l w heps hepsL hc
  have hv := momentCertificates_covariance prior s (Real.exp (3*h)) eps L (z w) _ _ (Real.exp_pos _) hcert
  have he : Real.exp (6*h) = Real.exp (3*h)^2 := by
    rw [show 6*h = (2:ℕ)*(3*h) by push_cast; ring, Real.exp_nat_mul]
  simpa only [Real.log_exp,he] using hv

theorem coarseAuxCertifiedSlot_covariance_source (heps : 0<eps) (hepsL : eps≤L)
    (hh : 0≤h) (hupper : 3*h≤Real.log 2)
    (hc : CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+3*h)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)))) ≤ 12*L ∧
    Posterior.clmFrobeniusSq (Channel.posteriorCovariance prior (s+3*h)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l))) ≤ 144*L^2 := by
  have hvlo : 1≤Real.exp (3*h) := Real.one_le_exp (by positivity)
  have hvhi : Real.exp (3*h)≤2 := (Real.exp_le_exp.mpr hupper).trans_eq (Real.exp_log (by norm_num))
  have hcert := coarseAuxCertifiedSlot_canonical_certificates prior hJ s h Cstar eps L ell z g0 g1 gs k l w heps hepsL hc
  constructor
  · simpa only [Real.log_exp] using momentCertificates_covariance_source prior s (Real.exp (3*h)) eps L (z w) _ _ hvlo hvhi hcert
  · simpa only [Real.log_exp] using momentCertificates_covariance_clm prior s (Real.exp (3*h)) eps L (z w) _ _ hvlo hvhi hcert

theorem coarseAuxCertifiedSlot_raw_covariance (heps : 0<eps) (hepsL : eps≤L)
    (hc : CoarseAuxCertifiedSlot prior s h eps L (z w) k.val l.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    let e := coarseAuxBaseEvent k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior e.1.time e.1.point)) ≤ 3*Real.exp (6*h)*L := by
  have hr := coarseAuxCertifiedSlot_reach prior s h eps L (z w) k.val l.val _ hc
  dsimp only
  rw [coarseAuxBaseEvent_time prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr,
    coarseAuxBaseEvent_point prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr]
  exact coarseAuxCertifiedSlot_covariance prior hJ s h Cstar eps L ell z g0 g1 gs k l w heps hepsL hc

end SqrtDiffusion.Algorithm.Execution
