import DiffusionLower.Model.Class
import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.EntropyDistance

/-!
# Common-oracle two-point reductions in the actual model

Source: `main_lower.tex`, Proposition `rare-ambiguity` and Proposition
`ambiguity`. These reductions retain extended-valued KL risks, including
infinite risks, and do not restrict the algorithm's number of evaluations.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity

variable {X : Type*} [MeasurableSpace X]

/-- One of the two errors to a common law retains a quarter of the squared
Hellinger separation. -/
theorem quarter_hellinger_le_one_error (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    SqrtDiffusion.squaredHellinger P Q / 4 ≤ SqrtDiffusion.squaredHellinger P R ∨
    SqrtDiffusion.squaredHellinger P Q / 4 ≤ SqrtDiffusion.squaredHellinger Q R := by
  have htri := SqrtDiffusion.sqrt_squaredHellinger_triangle P R Q
  rw [SqrtDiffusion.squaredHellinger_comm R Q] at htri
  have hP := Real.sq_sqrt (SqrtDiffusion.squaredHellinger_nonneg P R)
  have hQ := Real.sq_sqrt (SqrtDiffusion.squaredHellinger_nonneg Q R)
  have hPQ := Real.sq_sqrt (SqrtDiffusion.squaredHellinger_nonneg P Q)
  have h0 := Real.sqrt_nonneg (SqrtDiffusion.squaredHellinger P Q)
  have h1 := Real.sqrt_nonneg (SqrtDiffusion.squaredHellinger P R)
  have h2 := Real.sqrt_nonneg (SqrtDiffusion.squaredHellinger Q R)
  by_cases h : SqrtDiffusion.squaredHellinger P Q / 4 ≤ SqrtDiffusion.squaredHellinger P R
  · exact Or.inl h
  · right
    have : SqrtDiffusion.squaredHellinger P R < SqrtDiffusion.squaredHellinger P Q / 4 :=
      lt_of_not_ge h
    nlinarith [sq_nonneg (Real.sqrt (SqrtDiffusion.squaredHellinger P R) -
      Real.sqrt (SqrtDiffusion.squaredHellinger Q R))]

/-- The analogous common-law reduction from total variation separation. -/
theorem quarter_tv_sq_le_one_error (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    SqrtDiffusion.totalVariationDistance P Q ^ 2 / 4 ≤
        SqrtDiffusion.totalVariationDistance P R ^ 2 ∨
    SqrtDiffusion.totalVariationDistance P Q ^ 2 / 4 ≤
        SqrtDiffusion.totalVariationDistance Q R ^ 2 := by
  have htri := SqrtDiffusion.totalVariationDistance_triangle P R Q
  rw [SqrtDiffusion.totalVariationDistance_comm R Q] at htri
  have h0 := SqrtDiffusion.totalVariationDistance_nonneg P Q
  have h1 := SqrtDiffusion.totalVariationDistance_nonneg P R
  have h2 := SqrtDiffusion.totalVariationDistance_nonneg Q R
  by_cases h : SqrtDiffusion.totalVariationDistance P Q ^ 2 / 4 ≤
      SqrtDiffusion.totalVariationDistance P R ^ 2
  · exact Or.inl h
  · right
    nlinarith [sq_nonneg (SqrtDiffusion.totalVariationDistance P R -
      SqrtDiffusion.totalVariationDistance Q R)]

variable {d : ℕ} {dstar δ esc : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω)

/-- Equal supplied fields give exactly equal output laws, for the actual
adaptive algorithm and its private randomness. -/
theorem outputLaw_eq_of_oracle_eq (I J : Input d dstar δ esc)
    (h : I.oracle = J.oracle) : outputLaw A μ I = outputLaw A μ J := by
  simp only [outputLaw, h]

/-- Pointwise equality on all query points suffices. -/
theorem outputLaw_eq_of_field_eq (I J : Input d dstar δ esc)
    (h : ∀ t x, I.field t x = J.field t x) : outputLaw A μ I = outputLaw A μ J := by
  apply outputLaw_eq_of_oracle_eq A μ I J
  funext q
  exact h q.1 q.2

variable [IsProbabilityMeasure μ]

/-- Common-score ambiguity lower-bounds forward KL by terminal Hellinger
separation, with no finite-KL premise. -/
theorem hellinger_le_uniformForwardKL (I J : Input d dstar δ esc)
    (h : I.oracle = J.oracle) :
    ENNReal.ofReal (SqrtDiffusion.squaredHellinger I.target J.target / 4) ≤
      uniformForwardKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I J h
  rcases quarter_hellinger_le_one_error I.target J.target (outputLaw A μ I) with hI | hJ
  · exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans (forwardKL_le_uniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans (forwardKL_le_uniform A μ _ _ _ J))

/-- The same terminal separation lower-bounds reverse KL. -/
theorem hellinger_le_uniformReverseKL (I J : Input d dstar δ esc)
    (h : I.oracle = J.oracle) :
    ENNReal.ofReal (SqrtDiffusion.squaredHellinger I.target J.target / 4) ≤
      uniformReverseKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I J h
  rcases quarter_hellinger_le_one_error I.target J.target (outputLaw A μ I) with hI | hJ
  · rw [SqrtDiffusion.squaredHellinger_comm I.target (outputLaw A μ I)] at hI
    exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans (reverseKL_le_uniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    rw [SqrtDiffusion.squaredHellinger_comm J.target (outputLaw A μ J)] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_squaredHellinger_le_klDiv _ _).trans (reverseKL_le_uniform A μ _ _ _ J))

/-- Total variation separation gives a forward-KL obstruction. -/
theorem tv_sq_le_uniformForwardKL (I J : Input d dstar δ esc)
    (h : I.oracle = J.oracle) :
    ENNReal.ofReal (SqrtDiffusion.totalVariationDistance I.target J.target ^ 2 / 4) ≤
      uniformForwardKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I J h
  rcases quarter_tv_sq_le_one_error I.target J.target (outputLaw A μ I) with hI | hJ
  · exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans (forwardKL_le_uniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans (forwardKL_le_uniform A μ _ _ _ J))

/-- Total variation separation gives a reverse-KL obstruction. -/
theorem tv_sq_le_uniformReverseKL (I J : Input d dstar δ esc)
    (h : I.oracle = J.oracle) :
    ENNReal.ofReal (SqrtDiffusion.totalVariationDistance I.target J.target ^ 2 / 4) ≤
      uniformReverseKL A μ dstar δ esc := by
  have hsame := outputLaw_eq_of_oracle_eq A μ I J h
  rcases quarter_tv_sq_le_one_error I.target J.target (outputLaw A μ I) with hI | hJ
  · rw [SqrtDiffusion.totalVariationDistance_comm I.target (outputLaw A μ I)] at hI
    exact (ENNReal.ofReal_le_ofReal hI).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans (reverseKL_le_uniform A μ _ _ _ I))
  · simp only [hsame] at hJ
    rw [SqrtDiffusion.totalVariationDistance_comm J.target (outputLaw A μ J)] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans
      ((SqrtDiffusion.ofReal_totalVariationDistance_sq_le_klDiv _ _).trans (reverseKL_le_uniform A μ _ _ _ J))

end DiffusionLower.Ambiguity
