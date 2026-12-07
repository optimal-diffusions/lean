import SqrtDiffusion.Predictor.ActualPicardFrobenius
import Mathlib.Analysis.Calculus.MeanValue

/-! Conditional injectivity from derivative control on all chords between retained inputs.
No convexity or segment stability of the actual retained certificate set is asserted. -/
noncomputable section
namespace SqrtDiffusion.Predictor
open MeasureTheory Algorithm.Execution

section Segment
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounds along all chords give Lipschitz control even when S is nonconvex. -/
theorem lipschitzOnWith_of_segment_hasFDerivAt
    {f : E → F} {f' : E → E →L[ℝ] F} {S : Set E} {q : NNReal}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y, HasFDerivAt f (f' z) z)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y, ‖f' z‖ ≤ q) :
    LipschitzOnWith q f S := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  exact (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf x hx y hy z hz).hasFDerivWithinAt)
    (hbound x hx y hy) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
end Segment

section Frobenius
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d

theorem matrixCLM_clmMatrix (D : E →L[ℝ] E) :
    Posterior.matrixCLM (Posterior.clmMatrix D) = D := by
  have he : (Posterior.matrixCLM (Posterior.clmMatrix D)).toLinearMap = D.toLinearMap := by
    apply (EuclideanSpace.basisFun d ℝ).toBasis.ext
    intro i
    ext j
    simpa [Posterior.clmMatrix_apply] using
      Posterior.matrixCLM_single_apply (Posterior.clmMatrix D) j i
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun he v)

theorem norm_le_sqrt_clmFrobeniusSq (D : E →L[ℝ] E) :
    ‖D‖ ≤ Real.sqrt (Posterior.clmFrobeniusSq D) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  simpa only [matrixCLM_clmMatrix, Posterior.clmFrobeniusSq] using
    Posterior.norm_matrixCLM_le (Posterior.clmMatrix D) v

theorem lipschitzOnWith_half_of_segment_frobenius_quarter
    {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y, HasFDerivAt f (f' z) z)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y,
      Posterior.clmFrobeniusSq (f' z) ≤ 1 / 4) :
    LipschitzOnWith (1 / 2) f S := by
  apply lipschitzOnWith_of_segment_hasFDerivAt hf
  intro x hx y hy z hz
  refine (norm_le_sqrt_clmFrobeniusSq (f' z)).trans ?_
  change Real.sqrt _ ≤ (1 / 2 : ℝ)
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · convert hbound x hx y hy z hz using 1; norm_num
end Frobenius

section Actual
variable {d : Type*} [Fintype d] [DecidableEq d] {J : ℕ}
local notation "E" => EuclideanSpace ℝ d

/-- Explicit chord derivative control; no actual certificate-geometry claim. -/
theorem finePicardPerturbation_lipschitzOn_of_segment_frobenius_quarter
    (prior : Measure E) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (hJ : 2 ≤ J) (s h : ℝ) (k : ℕ) (u : ℝ) (S : Set E)
    (hsegment : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y,
      Posterior.clmFrobeniusSq (finePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4) :
    LipschitzOnWith (1 / 2) (finePicardPerturbation prior hJ s h k u) S := by
  exact lipschitzOnWith_half_of_segment_frobenius_quarter
    (fun _ _ _ _ z _ => hasFDerivAt_finePicardPerturbation prior hJ s h hp k u z)
    hsegment

/-- Conditional injectivity on possibly nonconvex S from control on all chords. -/
theorem canonicalFinePicard_injOn_of_segment_frobenius_quarter
    (prior : Measure E) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (hJ : 2 ≤ J) (s h : ℝ) (k : ℕ) (u : ℝ) (hu : s ≤ u) (S : Set E)
    (hsegment : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y,
      Posterior.clmFrobeniusSq (finePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4) :
    Set.InjOn (canonicalFinePicard prior hJ s h k u) S := by
  have hLip := finePicardPerturbation_lipschitzOn_of_segment_frobenius_quarter
    prior hp hJ s h k u S hsegment
  have hInj := Posterior.injOn_eulerMap_add_of_lipschitzOn prior hp s (u-s)
    (sub_nonneg.mpr hu) (by norm_num : (1 / 2 : NNReal) < 1) hLip
  simpa only [← canonicalFinePicard_eq_euler_add] using hInj

/-- Explicit chord derivative control; no actual certificate-geometry claim. -/
theorem coarsePicardPerturbation_lipschitzOn_of_segment_frobenius_quarter
    (prior : Measure E) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (hJ : 2 ≤ J) (s h : ℝ) (k : ℕ) (u : ℝ) (S : Set E)
    (hsegment : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y,
      Posterior.clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4) :
    LipschitzOnWith (1 / 2) (coarsePicardPerturbation prior hJ s h k u) S := by
  exact lipschitzOnWith_half_of_segment_frobenius_quarter
    (fun _ _ _ _ z _ => hasFDerivAt_coarsePicardPerturbation prior hJ s h hp k u z)
    hsegment

/-- Conditional injectivity on possibly nonconvex S from control on all chords. -/
theorem canonicalCoarsePicard_injOn_of_segment_frobenius_quarter
    (prior : Measure E) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (hJ : 2 ≤ J) (s h : ℝ) (k : ℕ) (u : ℝ) (hu : s ≤ u) (S : Set E)
    (hsegment : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ segment ℝ x y,
      Posterior.clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4) :
    Set.InjOn (canonicalCoarsePicard prior hJ s h k u) S := by
  have hLip := coarsePicardPerturbation_lipschitzOn_of_segment_frobenius_quarter
    prior hp hJ s h k u S hsegment
  have hInj := Posterior.injOn_eulerMap_add_of_lipschitzOn prior hp s (u-s)
    (sub_nonneg.mpr hu) (by norm_num : (1 / 2 : NNReal) < 1) hLip
  simpa only [← canonicalCoarsePicard_eq_euler_add] using hInj
end Actual
end SqrtDiffusion.Predictor
