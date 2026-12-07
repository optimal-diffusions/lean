import SqrtDiffusion.November.OccupationPotentialGradient
import SqrtDiffusion.Channel.JointPolynomialSmooth

open MeasureTheory Real
open SqrtDiffusion.Channel
open scoped ContDiff
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_tilt_weight (s u : ℝ) (hs : 0<s) (z x : E) :
    quadraticWeight (exp (u+log s)) (s • z) x = exp (-(s^2)*‖z-exp u • x‖^2/2) := by
  rw [quadraticWeight,exp_add,exp_log hs,mul_comm (exp u) s,←smul_smul,←smul_sub,norm_smul,
    Real.norm_of_nonneg hs.le,mul_pow]
  congr 1
  ring

theorem occupation_contDiff_covariance (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) : ContDiff ℝ ∞ (fun p : ℝ × E ↦ posteriorCovariance π₀ p.1 p.2) := by
  let m := fun p : ℝ × E ↦ posteriorMean π₀ p.1 p.2
  have hm : ContDiff ℝ ∞ m := contDiff_posteriorMean_joint π₀
  have h := (hm.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiff_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  convert h using 1
  funext p
  have hm' : HasFDerivAt m (fderiv ℝ m p) (p.1,p.2) := ((hm.differentiable (by simp)) p).hasFDerivAt
  have hc := hm'.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  exact (hasFDerivAt_posteriorMean π₀ h₂ p.1 p.2).unique hc

theorem occupation_contDiff_potential (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (ε s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2) := by
  have henc : ContDiff ℝ ∞ (fun p : ℝ × E ↦ (exp p.1,p.2)) := by fun_prop
  have hn := (contDiffOn_integral_weighted_polynomial_joint_infty π₀
    (f := fun _ ↦ (1 : ℝ)) continuous_const 1 (by norm_num) 0 (by intro x; simp)).comp_contDiff
      henc (fun p ↦ exp_pos p.1)
  have hN : ContDiff ℝ ∞ (fun p : ℝ × E ↦ normalizer π₀ p.1 p.2) := by
    simpa only [Function.comp_def,normalizer,quadraticNormalizer,smul_eq_mul,mul_one] using hn
  have hlog := hN.log (fun p ↦ (normalizer_pos π₀ p.1 p.2).ne')
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E ↦ (p.1+log s,s • p.2)) := by fun_prop
  exact ((operatorTrace.contDiff.comp (occupation_contDiff_covariance π₀ h₂)).add
    (contDiff_const.mul ((contDiff_snd.sub (contDiff_posteriorMean_joint π₀)).norm_sq (𝕜 := ℝ)))).sub
    (contDiff_const.mul ((hlog.comp hs).sub hlog))

theorem occupation_continuous_F (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) :
    Continuous (fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2)) :=
  (Real.continuous_sqrt.comp (show Continuous (fun C : E →L[ℝ] E ↦ operatorTrace (C.comp C)) by fun_prop)).comp
    (occupation_contDiff_covariance π₀ h₂).continuous

end SqrtDiffusion.November
