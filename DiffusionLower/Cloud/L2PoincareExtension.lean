import DiffusionLower.Cloud.DifferentiableApproximation
import Mathlib.Probability.Moments.Variance

/-!
# Passing genuine second moments through L2 approximation

All convergence hypotheses are intermediate analytic facts; the concrete
finite-energy consumer constructs them from its actual gradient.
-/

open MeasureTheory InnerProductSpace Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace DiffusionLower.Cloud
noncomputable section

variable {α F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ ν : Measure α}

theorem norm_toLp_sq_eq_integral {f : α → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ F] in
theorem tendsto_toLp_of_eLpNorm_sub {f : α → F} {g : ℕ → α → F}
    (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).comp hlim
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def, Function.comp_def,
    ENNReal.toReal_zero] using h

theorem tendsto_integral_norm_sq_of_eLpNorm_sub {f : α → F} {g : ℕ → α → F}
    (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖g n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have h := (tendsto_toLp_of_eLpNorm_sub hf hg hlim).norm.pow 2
  simpa only [norm_toLp_sq_eq_integral] using h

private theorem inner_toLp_const_one [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    ⟪(memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ)) 2 μ).toLp (fun _ => 1),
      hf.toLp f⟫ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,
    (memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ)) 2 μ).coeFn_toLp] with x hx h1
  rw [hx, h1]
  simp [RCLike.inner_apply]

theorem tendsto_integral_of_eLpNorm_two_sub [IsFiniteMeasure μ]
    {f : α → ℝ} {g : ℕ → α → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_const_nhds.inner (𝕜 := ℝ)
    (tendsto_toLp_of_eLpNorm_sub hf hg hlim)
      (f := fun _ : ℕ =>
        (memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ)) 2 μ).toLp (fun _ => 1))
  simpa only [inner_toLp_const_one] using h

theorem tendsto_variance_of_eLpNorm_sub [IsProbabilityMeasure μ]
    {f : α → ℝ} {g : ℕ → α → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ProbabilityTheory.variance (g n) μ) atTop
      (𝓝 (ProbabilityTheory.variance f μ)) := by
  have h := (tendsto_integral_norm_sq_of_eLpNorm_sub hf hg hlim).sub
    ((tendsto_integral_of_eLpNorm_two_sub hf hg hlim).pow 2)
  simpa only [ProbabilityTheory.variance_eq_sub hf,
    ProbabilityTheory.variance_eq_sub (hg _), Real.norm_eq_abs, sq_abs, Pi.pow_apply] using h

omit [InnerProductSpace ℝ F] in
/-- Domination of measures transfers actual L2 convergence, with no pointwise limit premise. -/
theorem tendsto_eLpNorm_of_measure_le_smul {f : α → F} {g : ℕ → α → F}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : μ ≤ C • ν)
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 μ) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hlim (a := C ^ (1 / (2 : ℝ≥0∞)).toReal)
    (Or.inr (by simp [hC]))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h)
  · intro n
    exact bot_le
  · intro n
    simpa using (eLpNorm_le_of_measure_le_smul (f := fun x => g n x - f x) (p := 2) hμ)

end
end DiffusionLower.Cloud

namespace DiffusionLower.Cloud
noncomputable section
open OAI.LeanBlast.KLS

private theorem integral_gradient_sq_eq_sum {m : ℕ} {μ : Measure (Euc m)}
    {f : Euc m → ℝ} (hgrad : MemLp (gradient f) 2 μ) :
    (∫ x, ‖gradient f x‖ ^ 2 ∂μ) =
      ∑ i : Fin m, ∫ x, (gradient f x i) ^ 2 ∂μ := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ (fun i _ => (memLp_gradient_component hgrad i).integrable_sq)

/-- The smooth-test inequality extends to compact differentiable functions
with their actual volume-L2 gradient. The approximation is constructed. -/
theorem poincare_of_compact_differentiable {m : ℕ} [NeZero m]
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : μ ≤ C • volume) (K : ℝ)
    (hP : ∀ g : Euc m → ℝ, IsTestFunction g →
      ProbabilityTheory.variance g μ ≤ K * ∫ x, ‖gradient g x‖ ^ 2 ∂μ)
    {f : Euc m → ℝ} (hf : Differentiable ℝ f) (hfc : HasCompactSupport f)
    (hgrad : MemLp (gradient f) 2 volume) :
    ProbabilityTheory.variance f μ ≤ K * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  obtain ⟨g, hg, hgc, hlim, hgradlim⟩ := exists_smooth_compact_approx hf hfc hgrad
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hgv (n : ℕ) : MemLp (g n) 2 volume :=
    (hg n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hggradv (n : ℕ) : MemLp (gradient (g n)) 2 volume :=
    (IsTestFunction.continuous_gradient ⟨hg n, hgc n⟩).memLp_of_hasCompactSupport
      (IsTestFunction.hasCompactSupport_gradient ⟨hg n, hgc n⟩)
  have hfm := hfv.of_measure_le_smul hC hμ
  have hgm (n : ℕ) := (hgv n).of_measure_le_smul hC hμ
  have hgradm := hgrad.of_measure_le_smul hC hμ
  have hggradm (n : ℕ) := (hggradv n).of_measure_le_smul hC hμ
  have hvar := tendsto_variance_of_eLpNorm_sub hfm hgm
    (tendsto_eLpNorm_of_measure_le_smul hC hμ hlim)
  have hcoord (i : Fin m) : Tendsto
      (fun n => ∫ x, (gradient (g n) x i) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (gradient f x i) ^ 2 ∂μ)) := by
    have h := tendsto_integral_norm_sq_of_eLpNorm_sub
      (memLp_gradient_component hgradm i)
      (fun n => memLp_gradient_component (hggradm n) i)
      (tendsto_eLpNorm_of_measure_le_smul hC hμ (hgradlim i))
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have henergy : Tendsto (fun n => ∫ x, ‖gradient (g n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 ∂μ)) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
    simpa only [integral_gradient_sq_eq_sum hgradm,
      integral_gradient_sq_eq_sum (hggradm _)] using h
  exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul K)
    (fun n => hP (g n) ⟨hg n, hgc n⟩)

end
end DiffusionLower.Cloud
