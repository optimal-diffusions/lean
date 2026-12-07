import SqrtDiffusion.Probability.HellingerLikelihood

/-! # Hellinger control by a genuine likelihood L2 deviation

The Hellinger square is the repository's unhalved convention. Both arguments
are probability laws, and the density identity is a measure identity.
-/

open MeasureTheory

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A probability likelihood's genuine L2 deviation dominates the unhalved Hellinger square. -/
theorem squaredHellinger_le_integral_density_sub_one_sq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hQ : Q = P.withDensity (fun x => ENNReal.ofReal (f x)))
    (hL2 : MemLp (fun x => f x - 1) 2 P) :
    squaredHellinger P Q ≤ ∫ x, (f x - 1) ^ 2 ∂P := by
  have hQP : Q ≪ P := by rw [hQ]; exact withDensity_absolutelyContinuous P _
  have hrn : (fun x => (Q.rnDeriv P x).toReal) =ᵐ[P] f := by
    rw [hQ]
    filter_upwards [Measure.rnDeriv_withDensity P hf.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hf0 x)]
  rw [squaredHellinger_eq_integral_rnDeriv P Q hQP]
  have hs : Integrable (fun x => (Real.sqrt ((Q.rnDeriv P x).toReal) - 1) ^ 2) P :=
    ((Probability.memLp_sqrtDensity Q P).sub (memLp_const 1)).integrable_sq
  apply integral_mono_ae hs hL2.integrable_sq
  filter_upwards [hrn] with x hx
  rw [hx]
  refine (Probability.sqrt_sub_one_sq_le_triangularDiscrim _ (hf0 x)).trans ?_
  exact div_le_self (sq_nonneg _) (by linarith [hf0 x])

end SqrtDiffusion
