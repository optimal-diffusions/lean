import DiffusionLower.Cloud.CondPoincare
import DiffusionLower.External.KLS.Sobolev.CompactApproximation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smooth approximation of actual differentiable finite-energy compact functions

The weak derivatives are constructed from the actual gradient by integration
by parts, without continuity of the derivative. The compact Sobolev
approximation supplier is the attributed openai/math port.
-/

open MeasureTheory InnerProductSpace Metric Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

theorem measurable_gradient (f : Euc m → ℝ) : Measurable (gradient f) :=
  (toDual ℝ (Euc m)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem gradient_component (f : Euc m → ℝ) (x : Euc m) (i : Fin m) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    _ = ⟪gradient f x, EuclideanSpace.single i 1⟫ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = _ := inner_gradient_left

theorem memLp_gradient_component {f : Euc m → ℝ} {μ : Measure (Euc m)}
    (hf : MemLp (gradient f) 2 μ) (i : Fin m) :
    MemLp (fun x => gradient f x i) 2 μ := by
  apply hf.of_le ((show Continuous (fun x : Euc m => x i) by fun_prop).measurable.comp
    (measurable_gradient f)).aestronglyMeasurable
  filter_upwards with x
  exact PiLp.norm_apply_le (gradient f x) i

/-- The actual derivative is a weak derivative, with no C1 assumption. -/
theorem hasWeakGrad_of_differentiable {f : Euc m → ℝ}
    (hf : Differentiable ℝ f) (hgrad : MemLp (gradient f) 2 volume) :
    OAI.DeGiorgi.HasWeakGrad (gradient f) f Set.univ := by
  intro i φ hφ hφc _
  simp only [Measure.restrict_univ]
  have hcomp := memLp_gradient_component hgrad i
  have hi : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * φ x) volume := by
    have h := (hcomp.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
    simpa only [smul_eq_mul, gradient_component, mul_comm] using h
  have hφd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφdc := hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport hφdc.mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => hf x) (fun x _ => hφ.differentiable (by simp) x)
  simpa only [gradient_component] using h

/-- A compact differentiable finite-energy function has its genuine Sobolev witness. -/
def compactGradientWitness {f : Euc m → ℝ}
    (hf : Differentiable ℝ f) (hfc : HasCompactSupport f)
    (hgrad : MemLp (gradient f) 2 volume) :
    OAI.DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) f Set.univ where
  memLp := by simpa using hf.continuous.memLp_of_hasCompactSupport hfc (p := 2)
  weakGrad := gradient f
  weakGrad_component_memLp := by
    intro i
    simpa using memLp_gradient_component hgrad i
  isWeakGrad := hasWeakGrad_of_differentiable hf hgrad

/-- The approximating sequence is derived from differentiability and actual finite energy. -/
theorem exists_smooth_compact_approx {f : Euc m → ℝ} [NeZero m]
    (hf : Differentiable ℝ f) (hfc : HasCompactSupport f)
    (hgrad : MemLp (gradient f) 2 volume) :
    ∃ g : ℕ → Euc m → ℝ,
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 volume) atTop (𝓝 0) ∧
      (∀ i : Fin m, Tendsto
        (fun n => eLpNorm (fun x => gradient (g n) x i - gradient f x i) 2 volume)
        atTop (𝓝 0)) := by
  obtain ⟨g, hg, hgc, _, hlim, hgradlim⟩ :=
    OAI.DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ
      (p := 2) (by norm_num) (compactGradientWitness hf hfc hgrad) hfc
  refine ⟨g, hg, hgc, ?_, ?_⟩
  · simpa using hlim
  · intro i
    simpa only [gradient_component, compactGradientWitness, ENNReal.ofReal_ofNat] using hgradlim i

end
end DiffusionLower.Cloud
