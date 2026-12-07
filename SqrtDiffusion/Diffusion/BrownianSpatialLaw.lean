import SqrtDiffusion.Diffusion.BrownianSpatialGaussian

/-! # Explicit complete spatial–time covariance matrices, including repeated coordinates -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a b : ℝ} (hab : a ≤ b)

def spatialTimeMatrix (t : κ → Set.Icc a b) (i : κ → ι) : Matrix κ κ ℝ :=
  fun k l => if i k=i l then min ((t k).val-a) ((t l).val-a) else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
 theorem covarianceMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X : κ → Ω → ℝ) (hX : ∀ k, MemLp (X k) 2 μ) :
    (Matrix.of (fun k l : κ => cov[X k,X l;μ])).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext k l
    simp [Matrix.conjTranspose,covariance_comm]
  · intro x
    have h := covarianceBilin_self_nonneg
      (μ := μ.map (fun ω => toLp 2 (fun k => X k ω))) (toLp 2 x)
    rw [covarianceBilin_apply_pi hX] at h
    convert h using 1
    simp only [star_trivial,Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

include hab in
omit [DecidableEq κ] in
theorem spatialTimeMatrix_posSemidef (t : κ → Set.Icc a b) (i : κ → ι) :
    (spatialTimeMatrix t i).PosSemidef := by
  have h := covarianceMatrix_posSemidef (fun k (w : VectorPath a b ι) => w (t k) (i k))
    (fun k => (spatial_eval_hasGaussianLaw hab (t k) (i k)).memLp_two)
  have he : Matrix.of (fun k l =>
      cov[fun w : VectorPath a b ι => w (t k) (i k),
        fun w : VectorPath a b ι => w (t l) (i l);vectorPathLaw hab ι]) = spatialTimeMatrix t i := by
    ext k l
    exact spatial_eval_covariance hab (t k) (t l) (i k) (i l)
  rwa [he] at h

theorem vectorPathLaw_finite_values (t : κ → Set.Icc a b) (i : κ → ι) :
    (vectorPathLaw hab ι).map (fun w => toLp 2 (fun k => w (t k) (i k))) =
      multivariateGaussian 0 (spatialTimeMatrix t i) := by
  apply gaussian_vector_law (spatialValues_hasGaussianLaw hab t i)
    (spatialTimeMatrix_posSemidef hab t i)
  · intro k
    exact spatial_eval_mean hab (t k) (i k)
  · intro k l
    exact spatial_eval_covariance hab (t k) (t l) (i k) (i l)

end SqrtDiffusion.Diffusion.Brownian
