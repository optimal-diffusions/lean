import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget

/-! # Directional complex hull means retain the actual starting covariance

The projection is complex linear in the field argument. Covariance eigenvalues
may vanish: no division or strictly positive directional variance is used.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- A fixed real direction gives a complex-linear, rather than conjugate-linear, projection. -/
def complexDirectionalProjection (e : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι →L[ℂ] ℂ :=
  innerSL ℂ (realEuclideanComplexification e)

theorem complexDirectionalProjection_apply (e : EuclideanSpace ℝ ι) (w : EuclideanSpace ℂ ι) :
    complexDirectionalProjection e w = ∑ i, (e i : ℂ)*w i := by
  simp [complexDirectionalProjection,innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,realEuclideanComplexification,mul_comm]

theorem complexDirectionalProjection_complexification (e v : EuclideanSpace ℝ ι) :
    complexDirectionalProjection e (realEuclideanComplexification v) = (⟪e,v⟫ : ℂ) := by
  simp [complexDirectionalProjection_apply,realEuclideanComplexification,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Genuine posterior integration identifies the directional variance, without a prior moment guard. -/
theorem integral_sq_inner_fluctuation_eq_quadratic (s : ℝ) (z e : EuclideanSpace ℝ ι) :
    (∫ y, ⟪e,Channel.posteriorFluctuation prior s z y⟫^2 ∂Channel.posterior prior s z) =
      ⟪e,Channel.posteriorCovariance prior s z e⟫ := by
  calc
    _ = ⟪Channel.posteriorCovariance prior s z e,e⟫ := by
      simpa only [pow_two] using (posteriorCovariance_inner_eq_fluctuation prior s z e e).symm
    _ = _ := by rw [real_inner_comm]

variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ : ℝ}

/-- The actual normalized mean is controlled in each direction by its true starting variance. -/
theorem positiveTrajectory_directional_mean_sq
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64*‖c‖*(positiveTrajectoryBudget L D Q δ+
      Real.log (16/((1/80)*min 1 L))) ≤ 1/80)
    (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab) (e : EuclideanSpace ℝ ι) :
    ‖complexDirectionalProjection e
      (normalizedHullIntegral (Channel.posterior prior s z)
        (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
        (trajStat prior s z u x) (trajCoeff σ c))‖^2 ≤
      2*positiveHullL2Budget prior s z u x σ c (positiveTrajectoryBudget L D Q δ)*
        ⟪e,Channel.posteriorCovariance prior s z e⟫ := by
  let M := positiveHullL2Budget prior s z u x σ c (positiveTrajectoryBudget L D Q δ)
  have hcontrol := positiveTrajectory_hull_control hT hσ hc
  have hM : 0 ≤ M := (integral_nonneg (fun y => sq_nonneg
    ‖hullLikelihood prior s z u x σ c y-1‖)).trans hcontrol.2.1.2
  have hV : 0 ≤ ⟪e,Channel.posteriorCovariance prior s z e⟫ := by
    rw [real_inner_comm]
    exact Channel.posteriorCovariance_nonneg prior s z e
  have hb := (hcontrol.2.2.2.2 e).1
  rw [integral_sq_inner_fluctuation_eq_quadratic prior s z e] at hb
  rw [complexDirectionalProjection_apply]
  simp_rw [actualHullMoment_apply prior s z u x hT.exp_start ha]
  -- Retain the approved conservative factor two, including the zero-variance case.
  exact hb.trans (by change M*_ ≤ 2*M*_; nlinarith only [mul_nonneg hM hV])

/-- The genuine L2 interpolation budget gives the uniform directional allowance. -/
theorem positiveTrajectory_directional_mean_sq_le
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64*‖c‖*(positiveTrajectoryBudget L D Q δ+
      Real.log (16/((1/80)*min 1 L))) ≤ 1/80)
    (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab)
    (heps : 3584*(‖c‖*positiveTrajectoryBudget L D Q δ/(1/80))^2 ≤
      32*interpolationRemainderConstant 2*Q) (e : EuclideanSpace ℝ ι) :
    ‖complexDirectionalProjection e
      (normalizedHullIntegral (Channel.posterior prior s z)
        (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
        (trajStat prior s z u x) (trajCoeff σ c))‖^2 ≤
      128*interpolationRemainderConstant 2*Q*⟪e,Channel.posteriorCovariance prior s z e⟫ := by
  have hV : 0 ≤ ⟪e,Channel.posteriorCovariance prior s z e⟫ := by
    rw [real_inner_comm]
    exact Channel.posteriorCovariance_nonneg prior s z e
  apply (positiveTrajectory_directional_mean_sq prior hT hσ hc ha e).trans
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (positiveHullL2Budget_le prior hT hσ heps) (by norm_num)) hV).trans_eq
      (by ring)

end SqrtDiffusion.Posterior
