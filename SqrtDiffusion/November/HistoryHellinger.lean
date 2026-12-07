import SqrtDiffusion.Probability.AdaptiveHellinger
import SqrtDiffusion.November.CapTransfer

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion.November

/-- At a common history, both processes draw the same selector and predictor
randomness. The Hellinger loss of the *recorded* round equals the endpoint
loss averaged over those common decisions, including singular endpoint laws. -/
theorem common_decision_round {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated D Y]
    (decision : Measure D) [IsProbabilityMeasure decision]
    (exactStep approxStep : Kernel D Y) [IsMarkovKernel exactStep] [IsMarkovKernel approxStep] :
    squaredHellinger (decision ⊗ₘ exactStep) (decision ⊗ₘ approxStep) =
      ∫ d, squaredHellinger (exactStep d) (approxStep d) ∂decision := by
  let w := fun p : D × Y ↦ Real.sqrt ((Kernel.rnDeriv approxStep exactStep p.1 p.2).toReal)
  have heq : Probability.sqrtDensity (decision ⊗ₘ approxStep) (decision ⊗ₘ exactStep)
      =ᵐ[decision ⊗ₘ exactStep] w := by
    filter_upwards [rnDeriv_measure_compProd_right decision approxStep exactStep] with p hp
    simp only [Probability.sqrtDensity, w, hp]
  have hi : Integrable w (decision ⊗ₘ exactStep) :=
    ((Probability.memLp_sqrtDensity _ _).integrable one_le_two).congr heq
  have row (d : D) : ∫ y, w (d,y) ∂(exactStep d) =
      ∫ y, Probability.sqrtDensity (approxStep d) (exactStep d) y ∂(exactStep d) := by
    apply integral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := approxStep) (η := exactStep) (a := d)]
      with y hy
    simp only [w, Probability.sqrtDensity, hy]
  simp_rw [squaredHellinger_eq_two_sub_integral_sqrtDensity]
  rw [integral_congr_ae heq, Measure.integral_compProd hi]
  simp_rw [← row]
  have hrow : Integrable (fun d ↦ ∫ y, w (d, y) ∂(exactStep d)) decision := hi.integral_compProd
  rw [integral_sub (integrable_const (2 : ℝ)) (hrow.const_mul 2), integral_const_mul]
  simp

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace.CountablyGenerated (X n)]
    (μ ν : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]

/-- Stepwise Hellinger comparison for two potentially different initial laws.
Round kernels are evaluated on the same prefix and averaged over exact histories. -/
theorem history_hellinger (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ≤
      7 * squaredHellinger μ ν + 7 * ∫ x, ∑ i : Fin n,
        squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
          (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n) := by
  let P := finiteHistoryLaw μ κ n
  let R := finiteHistoryLaw μ η n
  let Q := finiteHistoryLaw ν η n
  have hPR := squaredHellinger_finiteHistoryLaw_le_expectation μ κ η n
  have hRQ : squaredHellinger R Q ≤ squaredHellinger μ ν :=
    squaredHellinger_comp_le μ ν (Kernel.partialTraj η 0 n)
  have tri := sqrt_squaredHellinger_triangle P R Q
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) tri 2
  change squaredHellinger P R ≤ _ at hPR
  change squaredHellinger P Q ≤ _
  nlinarith [Real.sq_sqrt (squaredHellinger_nonneg P R),
    Real.sq_sqrt (squaredHellinger_nonneg R Q), Real.sq_sqrt (squaredHellinger_nonneg P Q),
    sq_nonneg (Real.sqrt (squaredHellinger P R) - 2 * Real.sqrt (squaredHellinger R Q)),
    squaredHellinger_nonneg P R, squaredHellinger_nonneg μ ν]

/-- Cap the two recorded processes by the identical history map. Both error
terms and the overflow probability are charged to the exact comparison law. -/
theorem capped_history_hellinger (n M : ℕ) {Y : Type*} [MeasurableSpace Y] [Zero Y]
    (K : (Π i : Iic n, X i) → ℕ) (hK : Measurable K)
    (out : (Π i : Iic n, X i) → Y) (hout : Measurable out) :
    squaredHellinger ((finiteHistoryLaw μ κ n).map out)
        ((finiteHistoryLaw ν η n).map (cappedOutput K M out)) ≤
      2 * (7 * squaredHellinger μ ν + 7 * ∫ x, ∑ i : Fin n,
        squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
          (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n)) +
      4 * (finiteHistoryLaw μ κ n).real {ω | M < K ω} :=
  (cap_transfer _ _ hK M hout).trans
    (add_le_add (mul_le_mul_of_nonneg_left (history_hellinger μ ν κ η n) (by norm_num)) le_rfl)

end SqrtDiffusion.November
