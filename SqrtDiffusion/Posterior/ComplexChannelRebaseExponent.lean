import SqrtDiffusion.Posterior.CommonReferenceExponent

/-!
# Exact complex channel exponent under a change of starting observation

The same complex physical time and point have different Euler displacements
relative to two starting observations. Their full exponents differ by the real
same-time likelihood exponent and a constant. All spatial pairings remain
bilinear; the quadratic and Euler-offset terms are retained exactly.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Additivity in the real signal of the complex bilinear pairing. -/
theorem complexBilinearRealDot_add_right (V : EuclideanSpace ℂ ι)
    (U W : EuclideanSpace ℝ ι) :
    complexBilinearRealDot V (U + W) =
      complexBilinearRealDot V U + complexBilinearRealDot V W := by
  simp [complexBilinearRealDot, mul_add, Finset.sum_add_distrib]

/-- Exact change of center and starting observation in the natural exponent. -/
theorem commonReferenceNaturalExponent_rebase
    (z₀ z₁ m₀ m₁ U : EuclideanSpace ℝ ι) (V : EuclideanSpace ℂ ι) (Q : ℂ) :
    commonReferenceNaturalExponent z₀ m₀ U V Q =
      commonReferenceNaturalExponent z₁ m₁ (U + (m₀ - m₁)) V Q +
        (⟪z₁ - z₀, U⟫ : ℂ) -
        commonReferenceNaturalExponent z₁ m₁ (m₀ - m₁) V Q := by
  simp only [commonReferenceNaturalExponent_linear, complexBilinearRealDot_complexification,
    complexBilinearRealDot_add_right, inner_sub_left, norm_add_sq_real,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [real_inner_comm (m₀ - m₁) U, inner_sub_left]
  push_cast
  ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The scalar correction for the same physical complex point in two starting charts. -/
def channelComplexRebaseConstant (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) : ℂ :=
  -commonReferenceNaturalExponent z₁ (Channel.posteriorMean prior s z₁)
    (Channel.posteriorMean prior s z₀ - Channel.posteriorMean prior s z₁)
    (Complex.exp τ • X) (Complex.exp τ ^ 2)

/-- At zero elapsed time the real channel exponent is the same-time linear likelihood. -/
theorem channelEulerTiltExponent_zero_eq_inner (s : ℝ)
    (z Δ y : EuclideanSpace ℝ ι) :
    channelEulerTiltExponent prior s 0 z Δ y =
      ⟪Δ, Channel.posteriorFluctuation prior s z y⟫ := by
  simp [channelEulerTiltExponent, channelEulerExponent]

/-- Reexpressing the same physical complex point preserves every Euler term exactly. -/
theorem channelComplexTiltExponent_rebase (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z₀
      (τ, X - realEuclideanComplexification z₀ -
        (Complex.exp τ - 1) • realEuclideanComplexification (Channel.posteriorMean prior s z₀)) y =
    channelComplexTiltExponent prior s z₁
      (τ, X - realEuclideanComplexification z₁ -
        (Complex.exp τ - 1) • realEuclideanComplexification (Channel.posteriorMean prior s z₁)) y +
      (channelEulerTiltExponent prior s 0 z₀ (z₁ - z₀) y : ℂ) +
      channelComplexRebaseConstant prior s z₀ z₁ τ X := by
  rw [channelComplexTiltExponent_eq_commonReference,
    channelComplexTiltExponent_eq_commonReference, channelEulerTiltExponent_zero_eq_inner]
  have hU : Channel.posteriorFluctuation prior s z₁ y =
      Channel.posteriorFluctuation prior s z₀ y +
        (Channel.posteriorMean prior s z₀ - Channel.posteriorMean prior s z₁) := by
    unfold Channel.posteriorFluctuation
    abel
  rw [hU]
  exact commonReferenceNaturalExponent_rebase z₀ z₁
    (Channel.posteriorMean prior s z₀) (Channel.posteriorMean prior s z₁)
    (Channel.posteriorFluctuation prior s z₀ y) (Complex.exp τ • X) (Complex.exp τ ^ 2)

/-- Pointwise weight factorization for the exact complex change of starting observation. -/
theorem exp_channelComplexTiltExponent_rebase (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
    Complex.exp (channelComplexTiltExponent prior s z₀
      (τ, X - realEuclideanComplexification z₀ -
        (Complex.exp τ - 1) • realEuclideanComplexification (Channel.posteriorMean prior s z₀)) y) =
    Complex.exp (channelComplexRebaseConstant prior s z₀ z₁ τ X) *
      ((Real.exp (channelEulerTiltExponent prior s 0 z₀ (z₁ - z₀) y) : ℂ) *
        Complex.exp (channelComplexTiltExponent prior s z₁
          (τ, X - realEuclideanComplexification z₁ -
            (Complex.exp τ - 1) •
              realEuclideanComplexification (Channel.posteriorMean prior s z₁)) y)) := by
  rw [channelComplexTiltExponent_rebase, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_exp]
  ring

/-- The constant factor is nonzero for every complex time and spatial point. -/
theorem exp_channelComplexRebaseConstant_ne_zero (s : ℝ)
    (z₀ z₁ : EuclideanSpace ℝ ι) (τ : ℂ) (X : EuclideanSpace ℂ ι) :
    Complex.exp (channelComplexRebaseConstant prior s z₀ z₁ τ X) ≠ 0 :=
  Complex.exp_ne_zero _

end SqrtDiffusion.Posterior
