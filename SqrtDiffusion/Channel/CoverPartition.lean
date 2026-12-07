import SqrtDiffusion.Channel.ExternalCover
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.Real.Sqrt
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Channel
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
lemma measurableSet_finite_disjointed {B : Fin n → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (i : Fin n) : MeasurableSet (disjointed B i) := by
  rw [disjointed_eq_inter_compl]
  exact (hB i).inter (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => (hB j).compl)))
lemma sum_disjointed_mass (μ : Measure X) [IsProbabilityMeasure μ] {B : Fin n → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hcover : μ (⋃ i, B i) = 1) :
    ∑ i, μ.real (disjointed B i) = 1 := by
  rw [← measureReal_iUnion_fintype (disjoint_disjointed B) (measurableSet_finite_disjointed hB)]
  rw [iUnion_disjointed, measureReal_def, hcover, ENNReal.toReal_one]
lemma sum_sqrt_mass_sq_le_card {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, Real.sqrt (p i))^2 ≤ (Fintype.card I : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i)) (fun _ => (1:ℝ))
  simpa only [mul_one, one_pow, Real.sq_sqrt (hp _), hs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, one_mul] using h
lemma sum_sqrt_disjointed_mass_sq_le (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Fin n → Set X} (hB : ∀ i, MeasurableSet (B i)) (hcover : μ (⋃ i, B i) = 1) :
    (∑ i, Real.sqrt (μ.real (disjointed B i)))^2 ≤ (n:ℝ) := by
  simpa using sum_sqrt_mass_sq_le_card (fun i => μ.real (disjointed B i))
    (fun i => measureReal_nonneg) (sum_disjointed_mass μ hB hcover)
end SqrtDiffusion.Channel
