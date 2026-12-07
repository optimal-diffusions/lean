import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectory
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistoryKL
import SqrtDiffusion.Algorithm.Execution.ExactCoarsePicardAddress
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullDensity

/-! # Literal legal-source addresses and full-record trajectory laws -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {c : Constants} {data : ProblemData}
variable (p : ExactSchedule c data) (x : ℝ) (hx0 : 0≤x) (hx1 : x≤p.hC)
variable (Cstar : ℝ) (a : ExactCoarsePrefixAddress p x hx0 hx1)
variable {H : Type*}
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))

abbrev ExactCoarseTrajectoryAddressGood (m : ℕ) (w : H) : Prop :=
  CoarseTrajectoryGoodPrefix prior (exactCoarsePrefixCell p x hx0 hx1 a).left
    (exactCoarsePrefixCell p x hx0 hx1 a).length (1/p.common.L2^2)
    (p.tolerance (exactCoarsePrefixCell p x hx0 hx1 a).length) (16*p.common.d1) (z w) m
    (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)

/-- The exact physical raw call, covariance certificate and original source domain together. -/
theorem exactCoarseTrajectoryAddress_raw (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
    (m : ℕ) (w : H) (hg : ExactCoarseTrajectoryAddressGood p x hx0 hx1 Cstar a prior z g0 g1 gs m w)
    (hm : m<p.common.J) (i j : Fin p.common.J) :
    let r := exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w
    let e := coarsePicardRawEvent m i j r
    r.2.2[2+2*p.common.J+m*coarseRoundAllowance p.common.J+i.val*p.common.J+j.val]? = some e ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior e.1.time e.1.point)) ≤
      7584*p.tolerance (exactCoarsePrefixCell p x hx0 hx1 a).length ∧
    e.1.time∈Set.Icc p.common.uMin p.common.uMax ∧ e.1.variance∈Set.Icc data.delta p.common.T := by
  obtain ⟨_,_,hlo,hhi,_⟩ := exactCoarsePrefixCell_geometry p x hx0 hx1 a
  have hh : ExactCoarseTrajectoryGoodPrefix p Cstar prior
      (exactCoarsePrefixCell p x hx0 hx1 a).left (exactCoarsePrefixCell p x hx0 hx1 a).length z g0 g1 gs m w := by
    simpa only [ExactCoarseTrajectoryGoodPrefix, ExactCoarseTrajectoryAddressGood, exactCoarseEulerAddressRecord_eq, one_div] using hg
  have hc := exactCoarseTrajectory_raw_covariance p Cstar prior _ _ z g0 g1 gs hcal hC hlo.le hhi m w hh hm i j
  have hr := coarseTrajectory_prefix_reaches prior p.common.two_le_J _ _ Cstar _ _ p.common.L2
    (16*p.common.d1) z g0 g1 gs w m hh hm
  have hr' : coarsePicardReach m (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w) := by
    simpa only [exactCoarseEulerAddressRecord_eq, one_div] using hr
  have hd := exactCoarsePicardAddress_query_domain p x hx0 hx1 Cstar a prior z g0 g1 gs m w hr' i j
  dsimp only
  constructor
  · simpa only [exactCoarseEulerAddressRecord_eq, one_div] using hc.1
  · exact ⟨by simpa only [exactCoarseEulerAddressRecord_eq, one_div] using hc.2,hd⟩

variable [MeasurableSpace H]
variable (m : ℕ) (A : Set H) (μ : Measure H)

abbrev exactCoarseTrajectoryAddressLaw : Measure (CoarseEulerRecord H p.common.J (Fin data.d)) :=
  coarseTrajectoryLaw prior p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
    (exactCoarsePrefixCell p x hx0 hx1 a).length Cstar (1/p.common.L2^2)
    (p.tolerance (exactCoarsePrefixCell p x hx0 hx1 a).length) p.common.L2 (16*p.common.d1) z g0 g1 gs m A μ

theorem exactCoarseTrajectoryAddressLaw_recover (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hgs : Measurable gs) :
    (exactCoarseTrajectoryAddressLaw p x hx0 hx1 Cstar a prior z g0 g1 gs m A μ).map Prod.fst =
      μ.restrict (A∩{w | ExactCoarseTrajectoryAddressGood p x hx0 hx1 Cstar a prior z g0 g1 gs m w}) := by
  unfold exactCoarseTrajectoryAddressLaw
  rw [coarseTrajectoryLaw_recover prior p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
      (exactCoarsePrefixCell p x hx0 hx1 a).length Cstar (1/p.common.L2^2)
      (p.tolerance (exactCoarsePrefixCell p x hx0 hx1 a).length) p.common.L2 (16*p.common.d1)
      z g0 g1 gs m A hz h0 h1 hgs μ]
  congr 1
  ext w
  simp only [coarseTrajectoryKeep, ExactCoarseTrajectoryAddressGood, exactCoarseEulerAddressRecord_eq, one_div]
end SqrtDiffusion.Algorithm.Execution
