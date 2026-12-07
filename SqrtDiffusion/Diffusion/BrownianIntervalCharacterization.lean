import SqrtDiffusion.Diffusion.BrownianIntervalLaw

/-! # A finite-dimensional characterization of the constructed full interval law -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {a b : ℝ} (hab : a ≤ b)

theorem scalarPathLaw_unique (μ : Measure (ScalarPath a b)) [IsProbabilityMeasure μ]
    (hG : IsGaussianProcess (fun t (w : ScalarPath a b) => w t) μ)
    (hm : ∀ t : Icc a b, (∫ w : ScalarPath a b, w t ∂μ) = 0)
    (hc : ∀ s t : Icc a b,
      cov[fun w : ScalarPath a b => w s,fun w : ScalarPath a b => w t;μ] =
        min (s.val-a) (t.val-a)) : μ = scalarPathLaw hab := by
  classical
  apply continuousPathLaw_ext
  intro I
  have hI : Measurable (fun w : ScalarPath a b => I.restrict (w : Icc a b → ℝ)) :=
    Measurable.of_eval (fun i : I => ContinuousMap.measurable_eval i.val)
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).measurableEmbedding.map_injective
  rw [Measure.map_map (by fun_prop) hI,Measure.map_map (by fun_prop) hI]
  change μ.map (fun w => toLp 2 (fun i : I => w i.val)) =
    (scalarPathLaw hab).map (fun w => toLp 2 (fun i : I => w i.val))
  rw [scalarPathLaw_finite_values]
  exact gaussian_vector_law (hG.hasGaussianLaw I)
    (minMatrix_posSemidef _ (fun i : I => sub_nonneg.mpr i.val.property.1))
    (fun i => hm i.val) (fun i j => hc i.val j.val)

end SqrtDiffusion.Diffusion.Brownian
