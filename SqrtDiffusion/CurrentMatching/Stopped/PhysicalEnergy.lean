import SqrtDiffusion.CurrentMatching.Stopped.PhysicalPaths
import SqrtDiffusion.CurrentMatching.Stopped.StoppedEnergy

/-! The exact stopped physical energy is an ordinary integral only until
the first physical spatial exit, clipped to the final endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
variable {ι : Type*} [Fintype ι] {h eta : ℝ}

def physicalStopTime (hh : 0≤h) (R : ℝ) (w : VectorPath 0 h ι) : Icc 0 h :=
  clippedTime hh (canonicalSpatialExit hh R) ((),w)

def physicalStoppedEnergy (hh : 0≤h) (R : ℝ)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) : ℝ :=
  ∫ u in (0:ℝ)..(physicalStopTime hh R w).val,
    ‖f u (forcingExtension hh w u)-g u (forcingExtension hh w u)‖^2

set_option maxHeartbeats 1600000 in
theorem stoppedEnergy_physical_scale (hh : 0≤h) (heta : 0<eta) (x : EuclideanSpace ℝ ι) (R : ℝ)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (omega : Unit × VectorPath 0 h ι) :
    stoppedEnergy (τ:=fun w => (clippedTime hh (physicalExit hh eta x R) w : WithTop (Icc 0 h)))
      (canonicalDriftCoefficient eta x f) (canonicalDriftCoefficient eta x g) omega=
      (1/(2*eta))*physicalStoppedEnergy hh R f g (physicalPathEquiv eta heta x omega) := by
  classical
  let w:=physicalPathEquiv (a:=0) (b:=h) eta heta x omega
  let T:=physicalStopTime hh R w
  have hTime : clippedTime hh (physicalExit hh eta x R) omega=T := rfl
  have hSigma : (Real.sqrt (2*eta))^2=2*eta:=Real.sq_sqrt (by positivity)
  have hInv : 0≤(Real.sqrt (2*eta))⁻¹:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold stoppedEnergy brownianFieldEnergy physicalStoppedEnergy
  rw [intervalIntegral.integral_of_le T.property.1,← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Ico,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u∈Icc (0:ℝ) h
    · have hEval : forcingExtension hh (physicalPathEquiv eta heta x omega) u=canonicalStatePath eta x omega.2 ⟨u,hu⟩ := by
        rw [forcingExtension_of_mem hh (physicalPathEquiv eta heta x omega) hu]
        rfl
      by_cases hCut : u<T.val
      · have hStop : ¬((clippedTime hh (physicalExit hh eta x R) omega : Icc 0 h) : WithTop (Icc 0 h))≤(⟨u,hu⟩ : Icc 0 h) := by
          rw [hTime,WithTop.coe_le_coe]
          exact not_le.mpr hCut
        have hIco : u∈Ico (0:ℝ) T.val:=⟨hu.1,hCut⟩
        simp only [indicator_of_mem hu,indicator_of_mem hIco,intervalZero,hu,dite_true,stopCoeff,hStop,ite_false,
          canonicalDriftCoefficient,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hInv,mul_pow,inv_pow,hSigma]
        rw [hEval]
        ring
      · have hStop : ((clippedTime hh (physicalExit hh eta x R) omega : Icc 0 h) : WithTop (Icc 0 h))≤(⟨u,hu⟩ : Icc 0 h) := by
          rw [hTime,WithTop.coe_le_coe]
          exact le_of_not_gt hCut
        have hIco : u∉Ico (0:ℝ) T.val:=fun h => hCut h.2
        simp only [indicator_of_mem hu,indicator_of_notMem hIco,intervalZero,hu,dite_true,stopCoeff,hStop,ite_true,
          sub_zero,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    · have hIco : u∉Ico (0:ℝ) T.val:=fun h => hu ⟨h.1,h.2.le.trans T.property.2⟩
      simp only [indicator_of_notMem hu,indicator_of_notMem hIco,mul_zero]

end SqrtDiffusion.CurrentMatching.Stopped
