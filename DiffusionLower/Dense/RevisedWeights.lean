import DiffusionLower.Dense.RevisedOracleAgreement
import DiffusionLower.Model.RevisedScoreDerivative
import DiffusionLower.Model.PointMass
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Actual posterior weights and retained fractions of the dense score

These are exactly the p_ij and c_ij used by Appendix A.1. All derivative
identities are raw positive-variance identities without a cutoff in space.
-/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize omega cutoff cutoff_nonneg cutoff_le_one
  exists_bound_deriv_cutoff deriv_cutoff_of_le_one deriv_cutoff_of_two_le contDiff_cutoff)

variable {d M : ℕ}

def atomPosterior (C : Book d M) (β t : ℝ) (ij : WordIndex M) (x : Euc d) : ℝ :=
  omega M β*likelihoodWeight C t x ij/likelihoodRatio C β t x

def retained (C : Book d M) (β K E t : ℝ) (ij : WordIndex M) (x : Euc d) : ℝ :=
  1-gate C β K E t*(1-cutoff (likelihoodWeight C t x ij/K))

theorem atomPosterior_nonneg (hd : 0 < d) (C : Book d M)
    {β t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (ht : 0 < t) (ij : WordIndex M) (x : Euc d) :
    0 ≤ atomPosterior C β t ij x :=
  div_nonneg (mul_nonneg (by unfold omega; positivity) (likelihoodWeight_nonneg hd C ht x ij))
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (half_le_likelihoodRatio hd C hβ hβ' ht x))

theorem sum_atomPosterior_le_one (hd : 0 < d) (C : Book d M)
    {β t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (ht : 0 < t) (x : Euc d) :
    (∑ ij, atomPosterior C β t ij x) ≤ 1 := by
  have hL := half_le_likelihoodRatio hd C hβ hβ' ht x
  have hp : 0 < likelihoodRatio C β t x := (by norm_num : (0:ℝ)<1/2).trans_le hL
  simp only [atomPosterior, ← Finset.sum_div, ← Finset.mul_sum]
  apply (div_le_one hp).2
  unfold likelihoodRatio
  linarith

theorem retained_mem_Icc (C : Book d M) (β K E t : ℝ) (ij : WordIndex M) (x : Euc d) :
    retained C β K E t ij x ∈ Set.Icc (0:ℝ) 1 := by
  have hg0 := gate_nonneg C β K E t
  have hg1 := gate_le_one C β K E t
  have hc0 := cutoff_nonneg (likelihoodWeight C t x ij/K)
  have hc1 := cutoff_le_one (likelihoodWeight C t x ij/K)
  unfold retained
  let v := 1-cutoff (likelihoodWeight C t x ij/K)
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  have hprod : gate C β K E t*v ≤ 1 :=
    (mul_le_mul_of_nonneg_right hg1 hv0).trans (by simpa only [one_mul] using hv1)
  exact ⟨sub_nonneg.mpr hprod, sub_le_self _ (mul_nonneg hg0 hv0)⟩

theorem oracle_retained_sum (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {β t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (ht : 0 < t) (K E : ℝ) (x : Euc d) :
    oracle C β K E t x = exactScore (Cloud.Revised.reference d) t x +
      t⁻¹ • ∑ ij, (atomPosterior C β t ij x*retained C β K E t ij x) •
        posteriorResidual C t x ij := by
  rw [oracle, ite_eq_left ht, exactScore_prior hd hM C hβ hβ' ht x, add_sub_assoc]
  congr 1
  unfold fullNumerator removedNumerator
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← sub_smul]
  congr 1
  unfold atomPosterior retained
  ring

private theorem hasFDerivAt_ratio_weight (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {t : ℝ} (ht : 0 < t)
    (y x : Euc d) (c : ℝ) :
    HasFDerivAt (fun z => c*gaussianKernel d t (z-y)/smoothedDensity ν t z)
      (innerSL ℝ ((c*gaussianKernel d t (x-y)/smoothedDensity ν t x/t) •
        (y-PhysicalChannel.posteriorMean ν t x))) x := by
  have hk := hasFDerivAt_smoothedDensity_dirac ht y x
  have hkf : smoothedDensity (Measure.dirac y) t = fun z => gaussianKernel d t (z-y) :=
    funext (smoothedDensity_dirac y t)
  rw [hkf] at hk
  have hD := PhysicalChannel.hasFDerivAt_smoothedDensity ν hν ht x
  have hg : 0 < smoothedDensity ν t x := PhysicalChannel.smoothedDensity_pos ν ht x
  have hinv := (hasFDerivAt_inv hg.ne').comp x hD
  have hp := (hk.const_mul c).mul hinv
  convert hp using 1
  · funext z
    simp only [Pi.mul_apply, Function.comp_def, div_eq_mul_inv]
  · ext z : 1
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, toDual_apply_apply,
      real_inner_smul_left, inner_sub_left, Function.comp_apply]
    field_simp [ht.ne',hg.ne']
    ring

theorem hasFDerivAt_atomPosterior (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {β t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (ht : 0 < t) (ij : WordIndex M) (x : Euc d) :
    HasFDerivAt (atomPosterior C β t ij)
      (innerSL ℝ ((atomPosterior C β t ij x/t) •
        ((C ij : Euc d)-PhysicalChannel.posteriorMean (prior C β) t x))) x := by
  let _ := isProbabilityMeasure_prior hd hM C hβ (hβ'.trans (by norm_num))
  have hLp : MemLp (id : Euc d → Euc d) 2 (prior C β) :=
    MemLp.of_bound (by fun_prop) _ (ae_norm_prior_le C β)
  have he : atomPosterior C β t ij =
      fun z => (omega M β/(cloudSize M ij.1 : ℝ))*gaussianKernel d t (z-(C ij : Euc d))/
        smoothedDensity (prior C β) t z := by
    funext z
    rw [smoothedDensity_prior hd C hβ (hβ'.trans (by norm_num)) ht z]
    unfold atomPosterior likelihoodWeight
    ring
  rw [he]
  exact hasFDerivAt_ratio_weight (prior C β) hLp ht (C ij) x _

theorem hasFDerivAt_likelihoodWeight (hd : 0 < d) (C : Book d M)
    {t : ℝ} (ht : 0 < t) (ij : WordIndex M) (x : Euc d) :
    HasFDerivAt (fun z => likelihoodWeight C t z ij)
      (innerSL ℝ ((likelihoodWeight C t x ij/t) • posteriorResidual C t x ij)) x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have h := hasFDerivAt_ratio_weight (Cloud.Revised.reference d)
    (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht (C ij) x ((cloudSize M ij.1 : ℝ)⁻¹)
  convert h using 1
  · funext z
    unfold likelihoodWeight referenceDensity
    ring
  · unfold likelihoodWeight posteriorResidual referenceDensity referenceMean
    congr 3
    ring

def cutoffWeightedDerivativeConstant : ℝ :=
  2*Classical.choose exists_bound_deriv_cutoff

theorem cutoffWeightedDerivativeConstant_nonneg : 0 ≤ cutoffWeightedDerivativeConstant :=
  mul_nonneg (by norm_num) (Classical.choose_spec exists_bound_deriv_cutoff).1

theorem abs_cutoff_deriv_mul_le {r : ℝ} (hr : 0 ≤ r) :
    |deriv cutoff r| * r ≤ cutoffWeightedDerivativeConstant := by
  by_cases h : r ≤ 2
  · have hb := (Classical.choose_spec exists_bound_deriv_cutoff).2 r
    unfold cutoffWeightedDerivativeConstant
    nlinarith [mul_le_mul hb h hr (Classical.choose_spec exists_bound_deriv_cutoff).1]
  · rw [deriv_cutoff_of_two_le (le_of_not_ge h),abs_zero,zero_mul]
    exact cutoffWeightedDerivativeConstant_nonneg

end
end DiffusionLower.Dense.Revised
