import DiffusionLower.Smoothness.TemperedCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Joint smoothness of the one-coordinate Gaussian bridge expectation,
including the moving mean and standard deviation. The actual integral
uses the smooth cutoff, not a discrete orthant query. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ContDiff Topology NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000

theorem sine_cutoff_all_derivatives_bounded (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, ‖iteratedDeriv j Dense.cutoff x‖≤C := by
  cases j with
  | zero =>
    exact ⟨1,zero_le_one,fun x => by
      rw [iteratedDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (Dense.cutoff_nonneg x)]
      exact Dense.cutoff_le_one x⟩
  | succ k =>
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
      (contDiff_iteratedDeriv_cutoff (k+1)).continuous.continuousOn
    refine ⟨max 0 C,le_max_left _ _,fun x => ?_⟩
    by_cases hx : x∈Icc (1:ℝ) 2
    · exact (hC x hx).trans (le_max_right _ _)
    · rw [iteratedDeriv_cutoff_eq_zero k hx,norm_zero]
      exact le_max_left _ _

private theorem gaussian_moment_integrable (k : ℕ) :
    Integrable (fun y : ℝ => y^k) (gaussianReal 0 1) := by
  have H := (memLp_id_gaussianReal' (μ:=0) (v:=1) k (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  apply H.mono' (by fun_prop)
  filter_upwards [] with y
  rw [norm_pow]
  rfl

def sineCutoffGaussianMoment (j k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∫ y, iteratedDeriv j Dense.cutoff (p.1+p.2*y)*y^k ∂gaussianReal 0 1

private def sineCutoffGaussianTerm (j k : ℕ) (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  iteratedDeriv j Dense.cutoff (p.1+p.2*y)*y^k

private def sineCutoffGaussianDerivative (j k : ℕ) (p : ℝ × ℝ) (y : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  sineCutoffGaussianTerm (j+1) k p y • ContinuousLinearMap.fst ℝ ℝ ℝ+
    sineCutoffGaussianTerm (j+1) (k+1) p y • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem sineCutoffGaussianTerm_derivative (j k : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    HasFDerivAt (fun q => sineCutoffGaussianTerm j k q y) (sineCutoffGaussianDerivative j k p y) p := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ+y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF (q : ℝ × ℝ) : F q=q.1+q.2*y := by
    change q.1+y*q.2=_
    ring
  have hc0 := ((contDiff_iteratedDeriv_cutoff j).differentiable (by simp) (F p)).hasDerivAt
  have hc := hc0.comp_hasFDerivAt p F.hasFDerivAt
  have hD := hc.mul_const (y^k)
  have he : (fun q => sineCutoffGaussianTerm j k q y)=(fun q => iteratedDeriv j Dense.cutoff (F q)*y^k) := by
    funext q
    rw [sineCutoffGaussianTerm,hF]
  rw [he]
  apply hD.congr_fderiv
  apply ContinuousLinearMap.ext
  intro q
  change y^k*(deriv (iteratedDeriv j Dense.cutoff) (F p)*F q)=
    (iteratedDeriv (j+1) Dense.cutoff (p.1+p.2*y)*y^k)*q.1+
      (iteratedDeriv (j+1) Dense.cutoff (p.1+p.2*y)*y^(k+1))*q.2
  rw [← iteratedDeriv_succ,hF p,hF q,pow_succ]
  ring

private theorem sineCutoffGaussianTerm_integrable (j k : ℕ) (p : ℝ × ℝ) :
    Integrable (sineCutoffGaussianTerm j k p) (gaussianReal 0 1) := by
  obtain ⟨C,hC,hB⟩ := sine_cutoff_all_derivatives_bounded j
  have hM : Measurable (sineCutoffGaussianTerm j k p) := by
    unfold sineCutoffGaussianTerm
    exact (((contDiff_iteratedDeriv_cutoff j).continuous.measurable).comp (by fun_prop)).mul (by fun_prop)
  apply ((gaussian_moment_integrable k).norm.const_mul C).mono' hM.aestronglyMeasurable
  filter_upwards [] with y
  rw [sineCutoffGaussianTerm,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem sineCutoffGaussianMoment_hasFDerivAt (j k : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (sineCutoffGaussianMoment j k)
      (sineCutoffGaussianMoment (j+1) k p • ContinuousLinearMap.fst ℝ ℝ ℝ+
        sineCutoffGaussianMoment (j+1) (k+1) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨C,hC,hB⟩ := sine_cutoff_all_derivatives_bounded (j+1)
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let b := fun y : ℝ => (C*‖y^k‖)*‖P‖+(C*‖y^(k+1)‖)*‖Q‖
  have hb : Integrable b (gaussianReal 0 1) :=
    (((gaussian_moment_integrable k).norm.const_mul C).mul_const _).add
      (((gaussian_moment_integrable (k+1)).norm.const_mul C).mul_const _)
  have hcont (j k : ℕ) (q : ℝ × ℝ) : Continuous (sineCutoffGaussianTerm j k q) := by
    unfold sineCutoffGaussianTerm
    exact ((contDiff_iteratedDeriv_cutoff j).continuous.comp (by fun_prop)).mul (by fun_prop)
  have hdcont : Continuous (sineCutoffGaussianDerivative j k p) := by
    unfold sineCutoffGaussianDerivative
    exact (((hcont _ _ _).smul continuous_const).add ((hcont _ _ _).smul continuous_const))
  have hd : HasFDerivAt (sineCutoffGaussianMoment j k)
      (∫ y, sineCutoffGaussianDerivative j k p y ∂gaussianReal 0 1) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun q y => sineCutoffGaussianTerm j k q y) (F':=sineCutoffGaussianDerivative j k)
      (bound:=b) univ_mem (Eventually.of_forall (fun q => (hcont _ _ q).aestronglyMeasurable))
      (sineCutoffGaussianTerm_integrable _ _ _) hdcont.aestronglyMeasurable
      (Eventually.of_forall (fun y q _ => by
        change ‖sineCutoffGaussianTerm (j+1) k q y • P+
            sineCutoffGaussianTerm (j+1) (k+1) q y • Q‖≤b y
        refine (norm_add_le _ _).trans ?_
        unfold b
        rw [norm_smul,norm_smul]
        simp only [sineCutoffGaussianTerm,norm_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)) (norm_nonneg _))))
      hb (Eventually.of_forall (fun y q _ => sineCutoffGaussianTerm_derivative j k q y))
  apply hd.congr_fderiv
  change (∫ y, sineCutoffGaussianTerm (j+1) k p y • P+
      sineCutoffGaussianTerm (j+1) (k+1) p y • Q ∂gaussianReal 0 1)=_
  rw [integral_add ((sineCutoffGaussianTerm_integrable _ _ _).smul_const _)
    ((sineCutoffGaussianTerm_integrable _ _ _).smul_const _),integral_smul_const,integral_smul_const]
  rfl

theorem sineCutoffGaussianMoment_smooth (j k : ℕ) :
    ContDiff ℝ ∞ (sineCutoffGaussianMoment j k) := by
  rw [contDiff_infty]
  intro n
  revert j k
  induction n with
  | zero =>
    intro j k
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.2 (fun p => (sineCutoffGaussianMoment_hasFDerivAt j k p).continuousAt)
  | succ n ih =>
    intro j k
    rw [show ((n+1:ℕ):WithTop ℕ∞)=(n:WithTop ℕ∞)+1 by push_cast; ring,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (sineCutoffGaussianMoment_hasFDerivAt j k p).differentiableAt,
      fun h => absurd h (by simp),?_⟩
    have hF : fderiv ℝ (sineCutoffGaussianMoment j k)=
        fun p => sineCutoffGaussianMoment (j+1) k p • ContinuousLinearMap.fst ℝ ℝ ℝ+
          sineCutoffGaussianMoment (j+1) (k+1) p • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext (fun p => (sineCutoffGaussianMoment_hasFDerivAt j k p).fderiv)
    rw [hF]
    exact ((ih _ _).smul contDiff_const).add ((ih _ _).smul contDiff_const)

end
end DiffusionLower.Revision20261203
