import SqrtDiffusion.Posterior.ActualCovarianceContraction

/-! # Pointwise actual Jeffreys bounds from a directional displacement allowance -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem continuous_covariance_segment_frobenius (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    Continuous (fun θ : ℝ => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x+θ • Δ)))) := by
  have hC : Continuous (Channel.posteriorCovariance prior u) :=
    continuous_iff_continuousAt.mpr fun z =>
      (Channel.hasFDerivAt_posteriorCovariance_centered prior hprior u z).continuousAt
  have hpath : Continuous (fun θ : ℝ => x+θ • Δ) := by fun_prop
  have he (i j : ι) : Continuous (fun θ : ℝ => channelCovarianceMatrix prior u (x+θ • Δ) i j) := by
    change Continuous (fun θ : ℝ => ⟪Channel.posteriorCovariance prior u (x+θ • Δ)
      (EuclideanSpace.basisFun ι ℝ i),EuclideanSpace.basisFun ι ℝ j⟫)
    exact ((hC.comp hpath).clm_apply continuous_const).inner continuous_const
  have hf : Continuous (fun θ : ℝ => frobeniusSq (channelCovarianceMatrix prior u (x+θ • Δ))) := by
    unfold frobeniusSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (he i j).pow 2
  exact hf.sqrt

/-- The exact segment identity has a genuine finite integral on both sides of comparison. -/
theorem toReal_jeffreys_segment_le_frobenius_of_directional (hprior : MemLp id 2 prior)
    (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) {A : ℝ} (hA : 0 ≤ A)
    (hdir : ∀ e : EuclideanSpace ℝ ι, ⟪e,Δ⟫^2 ≤ A*⟪e,Channel.posteriorCovariance prior s z e⟫) :
    (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u (x+Δ))).toReal ≤
      A*Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))*
        (∫ θ in Set.Icc (0:ℝ) 1,
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x+θ • Δ)))) := by
  have hi : IntegrableOn (fun θ : ℝ => Real.sqrt
      (frobeniusSq (channelCovarianceMatrix prior u (x+θ • Δ)))) (Set.Icc (0:ℝ) 1) volume :=
    (continuous_covariance_segment_frobenius prior hprior u x Δ).continuousOn.integrableOn_compact isCompact_Icc
  rw [toReal_jeffreys_segment_eq_setIntegral prior hprior]
  have hb := integral_mono (integrableOn_covariance_segment_quadratic prior hprior u x Δ)
    (hi.const_mul (A*Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))))
    (fun θ => posteriorCovariance_quadratic_le_frobenius_of_directional prior s u z (x+θ • Δ) Δ hA hdir)
  rw [integral_const_mul] at hb
  exact hb

end SqrtDiffusion.Posterior
