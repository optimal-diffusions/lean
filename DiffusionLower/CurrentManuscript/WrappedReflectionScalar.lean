import DiffusionLower.Revision20261203.PreprocessingWrappedVisibility
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Reflection of the genuine wrapped Gaussian and its uniform phase integral. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem realWrappedGaussian_even (ell : ℝ) (s : ℝ≥0) (x : ℝ) :
    realWrappedGaussian ell s (-x)=realWrappedGaussian ell s x := by
  unfold realWrappedGaussian
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply,Int.cast_neg]
  congr 1
  unfold gaussianPDFReal
  congr 2
  ring

theorem realWrappedGaussian_periodic {ell : ℝ} (hL : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    Function.Periodic (realWrappedGaussian ell s) ell := by
  intro x
  rw [realWrappedGaussian_eq_actual hL hs,realWrappedGaussian_eq_actual hL hs]
  congr 1
  simpa only [Int.cast_one,mul_one] using
    periodicOneDimWeight_integer_shift ell (gaussianPDF 0 s) x (1:ℤ)

theorem realWrappedGaussian_deriv_even (ell : ℝ) (s : ℝ≥0) (x : ℝ) :
    deriv (realWrappedGaussian ell s) (-x) = -deriv (realWrappedGaussian ell s) x := by
  have heq : (fun y => realWrappedGaussian ell s (-y))=realWrappedGaussian ell s :=
    funext (realWrappedGaussian_even ell s)
  have h := congrArg (fun f : ℝ → ℝ => deriv f x) heq
  rw [deriv_comp_neg] at h
  linarith

theorem realWrappedGaussian_deriv_periodic {ell : ℝ} (hL : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    Function.Periodic (deriv (realWrappedGaussian ell s)) ell := by
  intro x
  have heq : (fun y => realWrappedGaussian ell s (y+ell))=realWrappedGaussian ell s :=
    funext (realWrappedGaussian_periodic hL hs)
  have h := congrArg (fun f : ℝ → ℝ => deriv f x) heq
  simpa only [deriv_comp_add_const] using h

theorem integral_wrappedPhase_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ell : ℝ} (hL : 0<ell) (f : ℝ → E) (hf : Function.Periodic f ell) (a : ℝ) :
    (∫ u, f (a-u) ∂wrappedPhaseLaw ell) = ∫ u, f u ∂wrappedPhaseLaw ell := by
  rw [wrappedPhaseLaw,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_sub_left]
  simpa only [sub_add_cancel,zero_add,sub_zero] using hf.intervalIntegral_add_eq (a-ell) 0

theorem integral_wrappedPhase_odd {ell : ℝ} (hL : 0<ell) (f : ℝ → ℝ)
    (hf : Function.Periodic f ell) (a : ℝ) (hodd : ∀u, f (a-u) = -f u) :
    (∫ u, f u ∂wrappedPhaseLaw ell)=0 := by
  have h := integral_wrappedPhase_reflection hL f hf a
  simp_rw [hodd,integral_neg] at h
  linarith

end DiffusionLower.CurrentManuscript
