import SqrtDiffusion.Diffusion.BrownianSpatialPath

/-! # Whole spatial–time Gaussian tuples from independent complete coordinate paths -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)

theorem vectorPathLaw_coordinate (i : ι) :
    (vectorPathLaw hab ι).map (fun w => coordinatePath w i) = scalarPathLaw hab := by
  have h := (measurePreserving_eval (fun _ : ι => scalarPathLaw hab) i).map_eq
  rw [← vectorPathLaw_coordinates hab,Measure.map_map (measurable_pi_apply i) measurable_coordinatePath] at h
  exact h

theorem coordinatePath_measurePreserving (i : ι) :
    MeasurePreserving (fun w : VectorPath a b ι => coordinatePath w i)
      (vectorPathLaw hab ι) (scalarPathLaw hab) where
  measurable := (measurable_pi_apply i).comp measurable_coordinatePath
  map_eq := vectorPathLaw_coordinate hab i

theorem coordinatePaths_independent :
    iIndepFun (fun i (w : VectorPath a b ι) => coordinatePath w i) (vectorPathLaw hab ι) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (coordinatePath_measurePreserving hab i).aemeasurable)]
  simp only [vectorPathLaw_coordinates,vectorPathLaw_coordinate]

theorem coordinate_values_hasGaussianLaw {κ : Type*} [Fintype κ]
    (t : κ → Icc a b) (i : ι) :
    HasGaussianLaw (fun w : VectorPath a b ι => fun k => w (t k) i) (vectorPathLaw hab ι) := by
  have hm : Measurable (fun w : ScalarPath a b => fun k => w (t k)) :=
    Measurable.of_eval (fun k => ContinuousMap.measurable_eval (t k))
  have mp := coordinatePath_measurePreserving hab i
  constructor
  · exact (hm.comp mp.measurable).aemeasurable
  · change IsGaussian ((vectorPathLaw hab ι).map
      ((fun w : ScalarPath a b => fun k => w (t k)) ∘ (fun w => coordinatePath w i)))
    rw [← Measure.map_map hm mp.measurable,mp.map_eq]
    exact (scalar_values_hasGaussianLaw hab t).isGaussian_map

theorem spatialValues_hasGaussianLaw {κ : Type*} [Fintype κ]
    (t : κ → Icc a b) (i : κ → ι) :
    HasGaussianLaw (fun w : VectorPath a b ι => fun k => w (t k) (i k)) (vectorPathLaw hab ι) := by
  have hg := iIndepFun.hasGaussianLaw (fun j : ι => coordinate_values_hasGaussianLaw hab t j)
    ((coordinatePaths_independent hab).comp (fun _ w => fun k => w (t k))
      (fun _ => Measurable.of_eval (fun k => ContinuousMap.measurable_eval (t k))))
  let L : (ι → κ → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi (fun k => (ContinuousLinearMap.proj k : (κ → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (i k) : (ι → κ → ℝ) →L[ℝ] (κ → ℝ)))
  exact hg.map_fun L

theorem spatial_eval_hasGaussianLaw (t : Icc a b) (i : ι) :
    HasGaussianLaw (fun w : VectorPath a b ι => w t i) (vectorPathLaw hab ι) :=
  (spatialValues_hasGaussianLaw hab (fun _ : Unit => t) (fun _ => i)).eval ()

theorem spatial_eval_mean (t : Icc a b) (i : ι) :
    (∫ w : VectorPath a b ι, w t i ∂vectorPathLaw hab ι) = 0 := by
  have mp := coordinatePath_measurePreserving hab i
  have h := integral_map mp.aemeasurable
    (show AEStronglyMeasurable (fun w : ScalarPath a b => w t)
      ((vectorPathLaw hab ι).map (fun w => coordinatePath w i)) from
      (ContinuousMap.measurable_eval t).aestronglyMeasurable)
  rw [mp.map_eq,scalar_eval_mean] at h
  exact h.symm

theorem spatial_eval_covariance [DecidableEq ι] (s t : Icc a b) (i j : ι) :
    cov[fun w : VectorPath a b ι => w s i,fun w : VectorPath a b ι => w t j;vectorPathLaw hab ι] =
      if i=j then min (s.val-a) (t.val-a) else 0 := by
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    have mp := coordinatePath_measurePreserving hab i
    have h := covariance_map_fun (μ := vectorPathLaw hab ι)
      (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable mp.aemeasurable
    rw [mp.map_eq,scalar_eval_covariance] at h
    exact h.symm
  · rw [ite_eq_right hij]
    exact (((coordinatePaths_independent hab).indepFun hij).comp
      (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval t)).covariance_eq_zero
      (spatial_eval_hasGaussianLaw hab s i).memLp_two (spatial_eval_hasGaussianLaw hab t j).memLp_two

end SqrtDiffusion.Diffusion.Brownian
