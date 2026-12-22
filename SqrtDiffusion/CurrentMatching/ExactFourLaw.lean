import SqrtDiffusion.Probability.TotalVariation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

/-! Four disjoint decoding regions force a common output law to incur a
large average TV loss. This lemma is independent of their construction. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting
variable {X : Type*} [MeasurableSpace X]

theorem four_common_law_TV_floor (P : Fin 4 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Q : Measure X) [IsProbabilityMeasure Q] (dec : X → Fin 4) (hdec : Measurable dec)
    {err : ℝ} (hcorrect : ∀ i, 1-err ≤ (P i).real (dec ⁻¹' {i})) :
    3/4-err ≤ (∑ i, totalVariationDistance (P i) Q)/4 := by
  have hsumQ : (∑ i : Fin 4, Q.real (dec ⁻¹' {i})) = 1 := by
    have h := sum_measureReal_preimage_singleton (μ:=Q) (Finset.univ : Finset (Fin 4))
      (f:=dec) (fun i _ => hdec (measurableSet_singleton i))
    simpa using h
  have hpoint (i : Fin 4) : 1-err-Q.real (dec ⁻¹' {i}) ≤ totalVariationDistance (P i) Q :=
    (sub_le_sub_right (hcorrect i) _).trans
      ((le_abs_self _).trans (abs_measureReal_sub_le_totalVariationDistance _ _ _
        (hdec (measurableSet_singleton i))))
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hpoint i)
  rw [Finset.sum_sub_distrib,hsumQ] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem four_common_law_TV_floor_literal (P : Fin 4 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Q : Measure X) [IsProbabilityMeasure Q] (dec : X → Fin 4) (hdec : Measurable dec)
    (hcorrect : ∀ i, (15:ℝ)/16 ≤ (P i).real (dec ⁻¹' {i})) :
    (11:ℝ)/16 ≤ (∑ i, totalVariationDistance (P i) Q)/4 := by
  have h := four_common_law_TV_floor P Q dec hdec (err:=1/16) (by intro i; norm_num; exact hcorrect i)
  norm_num at h ⊢
  exact h

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
