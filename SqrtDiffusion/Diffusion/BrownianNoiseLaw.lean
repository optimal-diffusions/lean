import SqrtDiffusion.Diffusion.BrownianNoisePath

/-! # Full finite-dimensional noise laws for every real amplitude -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ℝ} (hab : a ≤ b) (σ : ℝ)

theorem noise_values_hasGaussianLaw (t : κ → Icc a b) (i : κ → ι) :
    HasGaussianLaw (fun w : VectorPath a b ι => fun k => w (t k) (i k)) (noisePathLaw hab ι σ) := by
  have hm : Measurable (fun w : VectorPath a b ι => fun k => w (t k) (i k)) :=
    Measurable.of_eval (fun k => (PiLp.continuous_apply 2 (fun _ : ι => ℝ) (i k)).measurable.comp
      (ContinuousMap.measurable_eval (t k)))
  have hG : HasGaussianLaw (fun w : VectorPath a b ι => fun k => (σ • w) (t k) (i k))
      (vectorPathLaw hab ι) := by
    convert (spatialValues_hasGaussianLaw hab t i).fun_smul σ using 1
    funext w k
    rfl
  constructor
  · exact hm.aemeasurable
  · rw [noisePathLaw,Measure.map_map hm (by fun_prop)]
    exact hG.isGaussian_map

theorem noise_eval_mean (t : Icc a b) (i : ι) :
    (∫ w : VectorPath a b ι, w t i ∂noisePathLaw hab ι σ) = 0 := by
  have hm : Measurable (fun w : VectorPath a b ι => w t i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  rw [noisePathLaw,integral_map (by fun_prop) hm.aestronglyMeasurable]
  change (∫ w : VectorPath a b ι, σ*w t i ∂vectorPathLaw hab ι) = 0
  rw [integral_const_mul,spatial_eval_mean,mul_zero]

theorem noise_eval_covariance [DecidableEq ι] (s t : Icc a b) (i j : ι) :
    cov[fun w : VectorPath a b ι => w s i,fun w : VectorPath a b ι => w t j;noisePathLaw hab ι σ] =
      σ^2*(if i=j then min (s.val-a) (t.val-a) else 0) := by
  have hm (t : Icc a b) (i : ι) : Measurable (fun w : VectorPath a b ι => w t i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  rw [noisePathLaw,covariance_map_fun (hm s i).aestronglyMeasurable (hm t j).aestronglyMeasurable
    (by fun_prop)]
  change cov[fun w : VectorPath a b ι => σ*w s i,fun w : VectorPath a b ι => σ*w t j;
    vectorPathLaw hab ι] = _
  rw [covariance_const_mul_left,covariance_const_mul_right,spatial_eval_covariance]
  ring

def noiseTimeMatrix [DecidableEq ι] (t : κ → Icc a b) (i : κ → ι) : Matrix κ κ ℝ :=
  Matrix.of (fun k l => σ^2*(if i k=i l then min ((t k).val-a) ((t l).val-a) else 0))

include hab in
 theorem noiseTimeMatrix_posSemidef [DecidableEq ι] (t : κ → Icc a b) (i : κ → ι) :
    (noiseTimeMatrix σ t i).PosSemidef := by
  have hG := noise_values_hasGaussianLaw hab σ t i
  have h := covarianceMatrix_posSemidef (fun k (w : VectorPath a b ι) => w (t k) (i k))
    (fun k => (hG.eval k).memLp_two)
  have he : Matrix.of (fun k l => cov[fun w : VectorPath a b ι => w (t k) (i k),
      fun w : VectorPath a b ι => w (t l) (i l);noisePathLaw hab ι σ]) = noiseTimeMatrix σ t i := by
    ext k l
    exact noise_eval_covariance hab σ (t k) (t l) (i k) (i l)
  rwa [he] at h

theorem noisePathLaw_finite_values [DecidableEq ι] [DecidableEq κ]
    (t : κ → Icc a b) (i : κ → ι) :
    (noisePathLaw hab ι σ).map (fun w => toLp 2 (fun k => w (t k) (i k))) =
      multivariateGaussian 0 (noiseTimeMatrix σ t i) := by
  apply gaussian_vector_law (noise_values_hasGaussianLaw hab σ t i)
    (noiseTimeMatrix_posSemidef hab σ t i)
  · intro k
    exact noise_eval_mean hab σ (t k) (i k)
  · intro k l
    exact noise_eval_covariance hab σ (t k) (t l) (i k) (i l)

end SqrtDiffusion.Diffusion.Brownian
