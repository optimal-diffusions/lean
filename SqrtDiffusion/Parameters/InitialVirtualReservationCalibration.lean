import SqrtDiffusion.Parameters.InitialVirtualCalibration
import SqrtDiffusion.Parameters.ReservationScaleBounds

/-! # Existing source-ordered constants discharge the initial virtual ranges -/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace Common
theorem initialVirtual_reservation_ranges (p : Common)
    (hc : FullReservationCalibration p.constants) : 1 ≤ p.L1 ∧ 16 ≤ p.L2 := by
  have hCT := p.constants.one_le_CT
  have hW : (1 : ℝ) ≤ p.constants.CW := by exact_mod_cast p.constants.one_le_CW
  have h2 : (1 : ℝ) ≤ p.constants.CL2 := by exact_mod_cast p.constants.one_le_CL2
  have hCL : 104 ≤ p.constants.CL1 := by linarith [hc.2]
  have hL1 : 104 ≤ p.L1 := hCL.trans p.reservation_CL1_le_L1
  have hpow : p.L1 ≤ p.L2 := by
    simpa only [pow_one, Common.L2] using
      pow_le_pow_right₀ p.one_lt_L1.le p.constants.one_le_CL2
  exact ⟨p.one_lt_L1.le, by linarith⟩
end Common

namespace ExactSchedule
variable {c : Constants} {data : ProblemData}
theorem initialVirtual_margins_of_reservation (p : ExactSchedule c data)
    (hc : FullReservationCalibration c) {h thetaCov thetaJ thetaMean : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC)
    (hCov : 0 < thetaCov) (hCov1 : thetaCov ≤ 1) (hJ : 0 < thetaJ) (hJM : thetaJ ≤ thetaMean) :
    InitialVirtualMargins p.common.L2 p.common.d1 h (p.tolerance h) thetaCov thetaJ thetaMean := by
  obtain ⟨hL1,hL2⟩ := p.common.initialVirtual_reservation_ranges hc
  exact p.initialVirtual_margins hh hhi hL1 hL2 hCov hCov1 hJ hJM
end ExactSchedule

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}
theorem initialVirtual_margins_of_reservation (p : ReferenceSchedule c data)
    (hc : FullReservationCalibration c) {h thetaCov thetaJ thetaMean : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC)
    (hCov : 0 < thetaCov) (hCov1 : thetaCov ≤ 1) (hJ : 0 < thetaJ) (hJM : thetaJ ≤ thetaMean) :
    InitialVirtualMargins p.common.L2 p.common.d1 h (p.tolerance h) thetaCov thetaJ thetaMean := by
  obtain ⟨hL1,hL2⟩ := p.common.initialVirtual_reservation_ranges hc
  exact p.initialVirtual_margins hh hhi hL1 hL2 hCov hCov1 hJ hJM
end ReferenceSchedule

end SqrtDiffusion.Parameters
