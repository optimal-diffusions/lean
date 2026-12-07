import SqrtDiffusion.Posterior.EqualTimeJeffreysSegment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullDirectionalMean
import SqrtDiffusion.Posterior.LogDetBounds
import SqrtDiffusion.Tests.CovarianceProbe
import SqrtDiffusion.Posterior.EulerDensity

/-! # Directional allowances contract against an actual posterior covariance

Genuine posterior L2 integrability precedes integral comparison. Integrating
against the later posterior fluctuation avoids covariance inversion and allows
singular covariances, without any independence hypothesis.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Every fixed continuous quadratic is genuinely integrable under the actual posterior. -/
theorem integrable_posterior_quadratic (u : ℝ) (x : EuclideanSpace ℝ ι)
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    Integrable (fun y => ⟪Channel.posteriorFluctuation prior u x y,
      B (Channel.posteriorFluctuation prior u x y)⟫) (Channel.posterior prior u x) := by
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) u x u x
  have hB := hU.continuousLinearMap_comp B
  apply (hU.norm.integrable_mul hB.norm).mono'
    (hU.aestronglyMeasurable.inner (𝕜 := ℝ) hB.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => norm_inner_le_norm (𝕜 := ℝ) _ _

/-- The finite matrix expansion is an exact integral identity, not a comparison of signed entries. -/
theorem integral_posterior_matrix_quadratic_eq_trace (u : ℝ) (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    (∫ y, ⟪Channel.posteriorFluctuation prior u x y,
      matrixCLM B (Channel.posteriorFluctuation prior u x y)⟫
      ∂Channel.posterior prior u x) = Matrix.trace (B*channelCovMat prior u x) := by
  classical
  let U := Channel.posteriorFluctuation prior u x
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) u x u x
  have hi (i : ι) : MemLp (fun y => U y i) 2 (Channel.posterior prior u x) :=
    by
      simpa only [U,EuclideanSpace.coe_proj] using
        hU.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hij (i j : ι) : Integrable (fun y => U y i*U y j) (Channel.posterior prior u x) :=
    (hi i).integrable_mul (hi j)
  have hq (y : EuclideanSpace ℝ ι) : ⟪U y,matrixCLM B (U y)⟫ =
      ∑ i, ∑ j, B i j*(U y j*U y i) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [matrixCLM_eq_mulVec]
    change (∑ j, B i j*U y j)*U y i = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∫ y, ∑ i, ∑ j, B i j*(U y j*U y i) ∂Channel.posterior prior u x :=
      integral_congr_ae (Filter.Eventually.of_forall hq)
    _ = ∑ i, ∑ j, B i j*(∫ y, U y j*U y i ∂Channel.posterior prior u x) := by
      rw [integral_finsetSum (Finset.univ : Finset ι) (fun i _ => integrable_finsetSum _ (fun j _ => (hij j i).const_mul (B i j)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum (Finset.univ : Finset ι) (fun j _ => (hij j i).const_mul (B i j))]
      simp only [integral_const_mul]
    _ = _ := by
      rw [channelCovMat,channelCovarianceMatrix_eq_secondMomentMatrix]
      rfl

/-- Exact contraction against any actual later posterior covariance. -/
theorem posteriorCovariance_quadratic_le_trace_of_directional
    (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) {A : ℝ} (_hA : 0 ≤ A)
    (hdir : ∀ e : EuclideanSpace ℝ ι, ⟪e,Δ⟫^2 ≤ A*⟪e,Channel.posteriorCovariance prior s z e⟫) :
    ⟪Δ,Channel.posteriorCovariance prior u x Δ⟫ ≤
      A*Matrix.trace (channelCovMat prior s z*channelCovMat prior u x) := by
  let U := Channel.posteriorFluctuation prior u x
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) u x u x
  have hSq := (memLp_two_iff_integrable_sq (hU.const_inner Δ).aestronglyMeasurable).mp (hU.const_inner Δ)
  have hQ := integrable_posterior_quadratic prior u x (Channel.posteriorCovariance prior s z)
  rw [← integral_sq_inner_fluctuation_eq_quadratic prior u x Δ]
  calc
    _ ≤ ∫ y, A*⟪U y,Channel.posteriorCovariance prior s z (U y)⟫ ∂Channel.posterior prior u x := by
      apply integral_mono hSq (hQ.const_mul A)
      intro y
      calc
        _ = ⟪U y,Δ⟫^2 := by rw [real_inner_comm]
        _ ≤ _ := hdir (U y)
    _ = _ := by
      rw [integral_const_mul]
      simp_rw [← Tests.gaussianMatrixLinearMap_channelCovariance]
      exact congrArg (A*·) (integral_posterior_matrix_quadratic_eq_trace prior u x (channelCovMat prior s z))

/-- Finite Frobenius Cauchy–Schwarz completes the actual covariance contraction. -/
theorem posteriorCovariance_quadratic_le_frobenius_of_directional
    (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) {A : ℝ} (hA : 0 ≤ A)
    (hdir : ∀ e : EuclideanSpace ℝ ι, ⟪e,Δ⟫^2 ≤ A*⟪e,Channel.posteriorCovariance prior s z e⟫) :
    ⟪Δ,Channel.posteriorCovariance prior u x Δ⟫ ≤
      A*Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))*
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) := by
  apply (posteriorCovariance_quadratic_le_trace_of_directional prior s u z x Δ hA hdir).trans
  exact (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_trace_mul_le (channelCovMat prior s z) (channelCovMat prior u x))) hA).trans_eq (by dsimp [channelCovMat]; ring)

end SqrtDiffusion.Posterior
