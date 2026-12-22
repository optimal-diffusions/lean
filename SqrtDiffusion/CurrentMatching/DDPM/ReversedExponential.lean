import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-! Ordinary Bochner-integral algebra for the two-reversal exponential transform.
No stochastic differentiation of sample paths is used. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.CurrentMatching.DDPM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem reversed_exponential_integral (Y : ℝ → E) (hY : Continuous Y) (h r : ℝ) :
    Real.exp (-h) • (Y r-Y 0)+
      (∫ q in (h-r)..h,Real.exp (-q) • (Y r-Y (h-q)))=
      Real.exp (r-h) • Y r-Real.exp (-h) • Y 0-
        ∫ v in (0:ℝ)..r,Real.exp (v-h) • Y v := by
  have hSub : (∫ q in (h-r)..h,Real.exp (-q) • (Y r-Y (h-q)))=
      ∫ v in (0:ℝ)..r,Real.exp (v-h) • (Y r-Y v) := by
    have H:=intervalIntegral.integral_comp_sub_left
      (fun v => Real.exp (v-h) • (Y r-Y v)) (a:=h-r) (b:=h) h
    have he : (fun q => Real.exp (h-q-h) • (Y r-Y (h-q)))=
        fun q => Real.exp (-q) • (Y r-Y (h-q)) := by
      funext q
      rw [show h-q-h = -q by ring]
    simpa only [he,sub_self,sub_sub_cancel] using H
  rw [hSub]
  have h1 : Continuous (fun v => Real.exp (v-h) • Y r):=by fun_prop
  have h2 : Continuous (fun v => Real.exp (v-h) • Y v):=by fun_prop
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_comp_sub_right,integral_exp]
  simp only [zero_sub]
  module

end SqrtDiffusion.CurrentMatching.DDPM
