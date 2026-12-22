import SqrtDiffusion.CurrentUpper.GuideCongruence

/-! The reference mean used by the program is exactly the manuscript's
formula from the original curve; no derivative access is needed for this mean. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift

def sourceCurveMean {d : ℕ} (eta : ℝ) (cache : E d) (curve : ℝ → E d) (t : ℝ) : E d :=
  Real.exp (-eta*t) • curve (lag eta t)+(Real.exp t-Real.exp ((1-2*eta)*t)) • cache

theorem measurable_sourceCurveMean {d : ℕ} (eta : ℝ) (cache : E d) (curve : ℝ → E d)
    (hm : Measurable curve) : Measurable (sourceCurveMean eta cache curve) := by
  unfold sourceCurveMean lag
  fun_prop

theorem boundedGuideMean_eq_sourceCurveMean {d : ℕ} {h eta : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (z cache : E d) (curve v : ℝ → E d)
    (hrep : ∀ t∈Icc (0:ℝ) h,curve t=z+∫ u in (0:ℝ)..t,v u) :
    EqOn (boundedGuideMean eta z cache v) (sourceCurveMean eta cache curve) (Icc (0:ℝ) h) := by
  intro t ht
  have hlag : lag eta t∈Icc (0:ℝ) h := by
    unfold lag
    constructor
    · exact mul_nonneg (sub_nonneg.mpr he1) ht.1
    · have H:=mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eta≤1) ht.1
      nlinarith only [H,ht.2]
  have he : Real.exp (-eta*t)*Real.exp (lag eta t)=Real.exp ((1-2*eta)*t) := by
    rw [← Real.exp_add]
    unfold lag
    congr 1
    ring
  unfold boundedGuideMean guidingMeanFromDisplacement gaussianReferenceMean guideDisplacement sourceCurveMean
  rw [hrep _ hlag]
  simp only [smul_add,smul_sub,smul_smul,sub_smul]
  rw [he]
  module

end SqrtDiffusion.CurrentUpper
