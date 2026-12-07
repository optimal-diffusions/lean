import SqrtDiffusion.Predictor.DirectTwoStartPicard
import SqrtDiffusion.Tests.EqualTimeJeffreys
import SqrtDiffusion.Probability.HellingerDistance

/-!
# A collision supplies the finite-prefix endpoint-pair Hellinger budget

The perturbation bound is at the selected target time, written `Bτ` below.
The three-link Hellinger transfer compares actual same-row/same-node endpoint
posteriors through their own starting laws. It does not assert a triangle
inequality for squared Hellinger itself.
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Predictor

/-- Completing the square gives constant one in the collision divergence bound. -/
theorem mul_inner_le_sq_of_collision {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d m e : E) (a B : ℝ)
    (hcollision : d + a • m = -e) (he : ‖e‖ ≤ 2 * B) :
    a * ⟪d, m⟫ ≤ B ^ 2 := by
  have hid : ‖d‖ ^ 2 + a * ⟪d, m⟫ = -⟪d, e⟫ := by
    calc
      _ = ⟪d, d + a • m⟫ := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      _ = _ := by rw [hcollision, inner_neg_right]
  have hip : -⟪d, e⟫ ≤ ‖d‖ * ‖e‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hb : ‖d‖ * ‖e‖ ≤ ‖d‖ * (2 * B) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
  nlinarith [sq_nonneg (‖d‖ - B)]

section Collision
variable {d : Type*} [Fintype d]
variable (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]

/-- A bounded perturbation collision bounds the actual finite start-time
Jeffreys sum by `Bτ² / (exp τ - 1)`. No prior moment assumption is needed here. -/
theorem posterior_jeffreys_le_of_euler_collision
    (s τ : ℝ) (hτ : 0 < τ) (x y Dx Dy : EuclideanSpace ℝ d) (Bτ : ℝ)
    (hDx : ‖Dx‖ ≤ Bτ) (hDy : ‖Dy‖ ≤ Bτ)
    (hcollision : Posterior.eulerMap prior s τ x + Dx = Posterior.eulerMap prior s τ y + Dy) :
    (jeffreysDiv (Channel.posterior prior s x) (Channel.posterior prior s y)).toReal ≤
      Bτ ^ 2 / (Real.exp τ - 1) := by
  have he : ‖Dx - Dy‖ ≤ 2 * Bτ := (norm_sub_le Dx Dy).trans (by linarith)
  have hcol : (x - y) + (Real.exp τ - 1) •
      (Channel.posteriorMean prior s x - Channel.posteriorMean prior s y) = -(Dx - Dy) := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = (Posterior.eulerMap prior s τ x + Dx) - (Posterior.eulerMap prior s τ y + Dy) := by
        simp only [Posterior.eulerMap, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hcollision
  have h := mul_inner_le_sq_of_collision (x - y)
    (Channel.posteriorMean prior s x - Channel.posteriorMean prior s y)
    (Dx - Dy) (Real.exp τ - 1) Bτ hcol he
  have ha : 0 < Real.exp τ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  rw [Tests.toReal_jeffreys_equalTime, le_div_iff₀ ha]
  nlinarith

/-- The repository's unhalved squared Hellinger distance is bounded by the
same causal collision budget, with no additional factor. -/
theorem posterior_squaredHellinger_le_of_euler_collision
    (s τ : ℝ) (hτ : 0 < τ) (x y Dx Dy : EuclideanSpace ℝ d) (Bτ : ℝ)
    (hDx : ‖Dx‖ ≤ Bτ) (hDy : ‖Dy‖ ≤ Bτ)
    (hcollision : Posterior.eulerMap prior s τ x + Dx = Posterior.eulerMap prior s τ y + Dy) :
    squaredHellinger (Channel.posterior prior s x) (Channel.posterior prior s y) ≤
      Bτ ^ 2 / (Real.exp τ - 1) := by
  have hH := ENNReal.toReal_mono (Tests.jeffreys_equalTime_ne_top prior s x y)
    (ofReal_squaredHellinger_le_jeffreysDiv (Channel.posterior prior s x) (Channel.posterior prior s y))
  rw [ENNReal.toReal_ofReal (squaredHellinger_nonneg _ _)] at hH
  exact hH.trans (posterior_jeffreys_le_of_euler_collision prior s τ hτ x y Dx Dy Bτ hDx hDy hcollision)

/-- Specialization to the exact Picard perturbations at the selected time.
It assumes only the two causal displacement bounds, not any covariance supplier. -/
theorem posterior_squaredHellinger_le_of_picard_collision
    {ι : Type*} {s h Λ : ℝ} (N : NodalOperator ι (EuclideanSpace ℝ d) s h Λ)
    (k : ℕ) (τ : ℝ) (hτ : 0 < τ) (x y : EuclideanSpace ℝ d) (Bτ : ℝ)
    (hx : ‖N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k (s + τ) -
      directEulerCurve s x (Channel.posteriorMean prior s x) (s + τ)‖ ≤ Bτ)
    (hy : ‖N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k (s + τ) -
      directEulerCurve s y (Channel.posteriorMean prior s y) (s + τ)‖ ≤ Bτ)
    (hcollision : N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k (s + τ) =
      N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k (s + τ)) :
    squaredHellinger (Channel.posterior prior s x) (Channel.posterior prior s y) ≤
      Bτ ^ 2 / (Real.exp τ - 1) := by
  apply posterior_squaredHellinger_le_of_euler_collision prior s τ hτ x y
    (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k (s + τ) -
      directEulerCurve s x (Channel.posteriorMean prior s x) (s + τ))
    (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k (s + τ) -
      directEulerCurve s y (Channel.posteriorMean prior s y) (s + τ)) Bτ hx hy
  simpa only [directEulerCurve, add_sub_cancel_left, Posterior.eulerMap, add_sub_cancel] using hcollision

end Collision

section HellingerTransfer
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Px Sx Sy Py : Measure Ω)
variable [IsProbabilityMeasure Px] [IsProbabilityMeasure Sx]
  [IsProbabilityMeasure Sy] [IsProbabilityMeasure Py]

/-- Three genuine square-root triangle steps through the two own-start laws. -/
theorem sqrt_squaredHellinger_le_two_own_start {η j₀ : ℝ}
    (hx : squaredHellinger Sx Px ≤ η) (hy : squaredHellinger Sy Py ≤ η)
    (hstart : squaredHellinger Sx Sy ≤ j₀) :
    Real.sqrt (squaredHellinger Px Py) ≤ 2 * Real.sqrt η + Real.sqrt j₀ := by
  have h1 := sqrt_squaredHellinger_triangle Px Sx Py
  have h2 := sqrt_squaredHellinger_triangle Sx Sy Py
  have hx' : Real.sqrt (squaredHellinger Px Sx) ≤ Real.sqrt η := by
    rw [squaredHellinger_comm]
    exact Real.sqrt_le_sqrt hx
  have hy' := Real.sqrt_le_sqrt hy
  have hs' := Real.sqrt_le_sqrt hstart
  linarith

/-- The explicit square-root guard gives the paired-node threshold `1/16`. -/
theorem squaredHellinger_le_one_sixteenth_of_two_own_start {η j₀ : ℝ}
    (hx : squaredHellinger Sx Px ≤ η) (hy : squaredHellinger Sy Py ≤ η)
    (hstart : squaredHellinger Sx Sy ≤ j₀)
    (hguard : 2 * Real.sqrt η + Real.sqrt j₀ ≤ 1 / 4) :
    squaredHellinger Px Py ≤ 1 / 16 := by
  have h := (sqrt_squaredHellinger_le_two_own_start Px Sx Sy Py hx hy hstart).trans hguard
  nlinarith [Real.sq_sqrt (squaredHellinger_nonneg Px Py),
    Real.sqrt_nonneg (squaredHellinger Px Py)]


/-- The same square-root guard also controls the two starting laws. -/
theorem squaredHellinger_start_le_one_sixteenth_of_guard {η j₀ : ℝ}
    (hstart : squaredHellinger Sx Sy ≤ j₀)
    (hguard : 2 * Real.sqrt η + Real.sqrt j₀ ≤ 1 / 4) :
    squaredHellinger Sx Sy ≤ 1 / 16 := by
  have h := Real.sqrt_le_sqrt hstart
  nlinarith [Real.sq_sqrt (squaredHellinger_nonneg Sx Sy),
    Real.sqrt_nonneg (squaredHellinger Sx Sy), Real.sqrt_nonneg η]

/-- Convenient scalar budgets `η,j₀ ≤ 1/144` imply the precise square-root guard. -/
theorem two_own_start_guard_of_one_144 {η j₀ : ℝ}
    (hη : η ≤ 1 / 144) (hj : j₀ ≤ 1 / 144) :
    2 * Real.sqrt η + Real.sqrt j₀ ≤ 1 / 4 := by
  have hs : Real.sqrt (1 / 144 : ℝ) = 1 / 12 := by
    have hs0 : 0 ≤ Real.sqrt (1 / 144 : ℝ) := Real.sqrt_nonneg _
    have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 144)
    nlinarith
  have he := Real.sqrt_le_sqrt hη
  have hj' := Real.sqrt_le_sqrt hj
  rw [hs] at he hj'
  linarith

end HellingerTransfer

/-- Actual finite-prefix transfer: both executions use row `j` at the very same
physical node time, and only rows below `K` are requested. -/
theorem posterior_picard_pair_squaredHellinger_le_one_sixteenth
    {ι d : Type*} [Fintype d] {s h Λ : ℝ}
    (N : NodalOperator ι (EuclideanSpace ℝ d) s h Λ)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (x y : EuclideanSpace ℝ d) (K : ℕ) {η j₀ : ℝ}
    (hstart : squaredHellinger (Channel.posterior prior s x) (Channel.posterior prior s y) ≤ j₀)
    (hx : ∀ j < K, ∀ p,
      squaredHellinger (Channel.posterior prior s x)
        (Channel.posterior prior (N.node p)
          (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))) ≤ η)
    (hy : ∀ j < K, ∀ p,
      squaredHellinger (Channel.posterior prior s y)
        (Channel.posterior prior (N.node p)
          (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p))) ≤ η)
    (hguard : 2 * Real.sqrt η + Real.sqrt j₀ ≤ 1 / 4) :
    ∀ j < K, ∀ p,
      squaredHellinger
        (Channel.posterior prior (N.node p)
          (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p)))
        (Channel.posterior prior (N.node p)
          (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p))) ≤ 1 / 16 := by
  intro j hj p
  exact squaredHellinger_le_one_sixteenth_of_two_own_start _ _ _ _
    (hx j hj p) (hy j hj p) hstart hguard

end SqrtDiffusion.Predictor
