import DiffusionLower.CurrentManuscript.WrappedReflectionScalar
import DiffusionLower.CurrentManuscript.LikelihoodTruncation
import Mathlib.MeasureTheory.Integral.Pi

/-! Every likelihood truncation of the actual wrapped gradient has exactly zero mean. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1600000

theorem wrappedWordReal_fiber_periodic {m : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc (m+1)) (i : Fin (m+1)) (u : Fin m → ℝ) :
    Function.Periodic (fun z => wrappedWordReal ell s p (i.insertNth z u)) ell := by
  intro z
  dsimp only
  rw [wrappedWordReal_as_product hL hs,wrappedWordReal_as_product hL hs]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp only [Fin.insertNth_apply_same]
    rw [show z+ell-p i=(z-p i)+ell by ring]
    exact realWrappedGaussian_periodic hL hs _
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp only [Fin.insertNth_apply_succAbove]

theorem wrappedWordReal_fiber_reflection {m : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc (m+1)) (i : Fin (m+1)) (u : Fin m → ℝ) (z : ℝ) :
    wrappedWordReal ell s p (i.insertNth (2*p i-z) u)=wrappedWordReal ell s p (i.insertNth z u) := by
  rw [wrappedWordReal_as_product hL hs,wrappedWordReal_as_product hL hs]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp only [Fin.insertNth_apply_same]
    rw [show 2*p i-z-p i=-(z-p i) by ring]
    exact realWrappedGaussian_even ell s _
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp only [Fin.insertNth_apply_succAbove]

theorem wrappedLogGradient_fiber_periodic {m : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc (m+1)) (i : Fin (m+1)) (u : Fin m → ℝ) :
    Function.Periodic (fun z => wrappedLogGradient ell s p (i.insertNth z u) i) ell := by
  intro z
  simp only [wrappedLogGradient,WithLp.ofLp_toLp,Fin.insertNth_apply_same]
  change -deriv (realWrappedGaussian ell s) (z+ell-p i)/realWrappedGaussian ell s (z+ell-p i)=_
  rw [show z+ell-p i=(z-p i)+ell by ring,realWrappedGaussian_deriv_periodic hL hs,
    realWrappedGaussian_periodic hL hs]

theorem wrappedLogGradient_fiber_reflection {m : ℕ} (ell : ℝ) (s : ℝ≥0)
    (p : Euc (m+1)) (i : Fin (m+1)) (u : Fin m → ℝ) (z : ℝ) :
    wrappedLogGradient ell s p (i.insertNth (2*p i-z) u) i =
      -wrappedLogGradient ell s p (i.insertNth z u) i := by
  simp only [wrappedLogGradient,WithLp.ofLp_toLp,Fin.insertNth_apply_same]
  change -deriv (realWrappedGaussian ell s) (2*p i-z-p i)/realWrappedGaussian ell s (2*p i-z-p i)=_
  rw [show 2*p i-z-p i=-(z-p i) by ring,realWrappedGaussian_deriv_even,realWrappedGaussian_even]
  change -(-deriv (realWrappedGaussian ell s) (z-p i))/realWrappedGaussian ell s (z-p i)=
    -(-deriv (realWrappedGaussian ell s) (z-p i)/realWrappedGaussian ell s (z-p i))
  ring

theorem wrapped_gradient_truncated_mean_zero {m : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc m) (A : ℝ) (hA : 0<A) :
    (∫u,truncatedWeightedVector (wrappedWordReal ell s p) (wrappedLogGradient ell s p) A u
      ∂Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell))=0 := by
  let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let F := truncatedWeightedVector W G A
  have hF : Measurable F := Measurable.ite
    (measurableSet_le (wrappedWordReal_measurable ell s p) measurable_const)
    ((wrappedWordReal_measurable ell s p).smul (wrappedLogGradient_measurable ell s p)) measurable_const
  have hBound (u : Fin m → ℝ) : ‖F u‖≤A*wrappedLogGradientUpper m ell s := by
    dsimp only [F,truncatedWeightedVector]
    split_ifs with hu
    · rw [norm_smul,Real.norm_of_nonneg (wrappedWordReal_pos hL hs p u).le]
      exact mul_le_mul hu (wrappedLogGradient_norm_le hL hs p u) (norm_nonneg _) hA.le
    · simp only [norm_zero]
      positivity [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  have hFI : Integrable F μ := (Dense.bounded_vector_memLp_two μ hF _ hBound).integrable (by norm_num)
  cases m with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    ext i
    let L := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin (m+1) => ℝ) i
    have hLI : Integrable (fun u => L (F u)) μ := L.integrable_comp hFI
    change L (∫u,F u ∂μ)=0
    rw [← L.integral_comp_comm hFI]
    let μs := fun _ : Fin (m+1) => wrappedPhaseLaw ell
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
    have he := (measurePreserving_piFinSuccAbove μs i).symm
    rw [← he.integral_comp' (fun u => L (F u))]
    have hJI : Integrable (fun x => L (F (e x))) ((wrappedPhaseLaw ell).prod (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell))) :=
      (he.integrable_comp_emb e.measurableEmbedding).mpr hLI
    rw [integral_prod_symm _ hJI]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro u
    let f : ℝ → ℝ := fun z => L (F (i.insertNth z u))
    have hpF : Function.Periodic f ell := by
      intro z
      dsimp only [f,F,truncatedWeightedVector,L,W]
      have hw := wrappedWordReal_fiber_periodic hL hs p i u z
      dsimp only at hw
      rw [hw]
      split_ifs
      · simp only [map_smul]
        change W (i.insertNth z u)*wrappedLogGradient ell s p (i.insertNth (z+ell) u) i=_
        have hg := wrappedLogGradient_fiber_periodic hL hs p i u z
        dsimp only at hg
        rw [hg]
        rfl
      · rfl
    have hodd (z : ℝ) : f (2*p i-z) = -f z := by
      dsimp only [f,F,truncatedWeightedVector,L,W]
      rw [wrappedWordReal_fiber_reflection hL hs p i u z]
      split_ifs
      · simp only [map_smul]
        change W (i.insertNth z u)*wrappedLogGradient ell s p (i.insertNth (2*p i-z) u) i=_
        rw [wrappedLogGradient_fiber_reflection]
        change W (i.insertNth z u)*(-G (i.insertNth z u) i)=-(W (i.insertNth z u)*G (i.insertNth z u) i)
        ring
      · simp
    change (∫z,f z ∂wrappedPhaseLaw ell)=0
    exact
      integral_wrappedPhase_odd hL f hpF (2*p i) hodd

end DiffusionLower.CurrentManuscript
