import SqrtDiffusion.November.JointSpatialStein

open MeasureTheory Set
open scoped Topology NNReal
noncomputable section
namespace SqrtDiffusion.November

/-- Average the compact spatial identity before taking the cutoff to
infinity. Only local latent-product integrability is required. No
interchange of differentiation with a prior integral is assumed. -/
theorem averaged_spatial_stein {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Y] [Fintype ι] (π₀ : Measure Y) [SFinite π₀]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (v : ι → E) (W : E → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W)
    (Z : Y → ι → E → ℝ) (hZ : ∀ y i, ContDiff ℝ 1 (Z y i))
    (B : ι → E → ℝ) (bulk : E → ℝ) (iB : ∀ i, Integrable (B i) μ) (ib : Integrable bulk μ)
    (average : ∀ᵐ x ∂μ, bulk x = ∑ i, ∫ y, lineDeriv ℝ W x (v i)*Z y i x+
        W x*fderiv ℝ (Z y i) x (v i) ∂π₀)
    (flux : ∀ i x, B i x = ∫ y, W x*Z y i x ∂π₀)
    (localInt : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∀ i,
      Integrable (fun p : Y × E ↦ χ p.2*(lineDeriv ℝ W p.2 (v i)*Z p.1 i p.2+
        W p.2*fderiv ℝ (Z p.1 i) p.2 (v i))) (π₀.prod μ) ∧
      Integrable (fun p : Y × E ↦ fderiv ℝ χ p.2 (v i)*(W p.2*Z p.1 i p.2)) (π₀.prod μ)) :
    ∫ x, bulk x ∂μ = 0 := by
  classical
  apply spatial_cutoff_limit μ v B bulk ib iB
  intro χ hχ hs
  let left i (p : Y × E) := χ p.2*(lineDeriv ℝ W p.2 (v i)*Z p.1 i p.2+
    W p.2*fderiv ℝ (Z p.1 i) p.2 (v i))
  let right i (p : Y × E) := fderiv ℝ χ p.2 (v i)*(W p.2*Z p.1 i p.2)
  have ints i : Integrable (left i) (π₀.prod μ) ∧ Integrable (right i) (π₀.prod μ) :=
    localInt χ hχ hs i
  have row i : (∫ p, left i p ∂π₀.prod μ) = -(∫ p, right i p ∂π₀.prod μ) := by
    rw [integral_prod _ (ints i).1,integral_prod _ (ints i).2,←integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (compact_stein_coordinate μ χ W (Z y i)
      (v i) hχ hs hW (hZ y i)).2)
  have expand : ∀ᵐ x ∂μ, χ x*bulk x = ∑ i, ∫ y, left i (y,x) ∂π₀ := by
    filter_upwards [average] with x hx
    rw [hx,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ (integral_const_mul ..).symm)
  have collapse i x : (∫ y, right i (y,x) ∂π₀) = fderiv ℝ χ x (v i)*B i x := by
    rw [flux]; exact integral_const_mul (μ := π₀) (fderiv ℝ χ x (v i)) (fun y ↦ W x*Z y i x)
  calc
    _ = ∫ x, ∑ i, ∫ y, left i (y,x) ∂π₀ ∂μ := integral_congr_ae expand
    _ = ∑ i, ∫ p, left i p ∂π₀.prod μ := by
      rw [integral_finsetSum _ (fun i _ ↦ (ints i).1.integral_prod_right)]
      exact Finset.sum_congr rfl (fun i _ ↦ (integral_prod_symm _ (ints i).1).symm)
    _ = -∑ i, ∫ x, fderiv ℝ χ x (v i)*B i x ∂μ := by
      simp_rw [row,Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_prod_symm _ (ints i).2]
      exact integral_congr_ae (ae_of_all _ (collapse i))

end SqrtDiffusion.November
