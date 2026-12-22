import SqrtDiffusion.CurrentMatching.ExactFiniteAffinity
import DiffusionLower.Revision20261203.PreprocessingFiniteDecoding
import Mathlib.MeasureTheory.Constructions.Pi

/-! The real finite-alphabet likelihood quantities are the actual atom
probabilities of the corresponding probability measures and product laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem finite_tv_eq_variation (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDistance P Q = variation (fun a => P.real {a}) (fun a => Q.real {a}) := by
  classical
  let v := fun a => P.real {a}-Q.real {a}
  have he (s : Finset A) : (∑ a∈s, v a) = P.real s-Q.real s := by
    unfold v
    simp only [measureReal_def,Finset.sum_sub_distrib]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top P {i}),
      ← ENNReal.toReal_sum (fun i _ => measure_ne_top Q {i}),sum_measure_singleton,sum_measure_singleton]
  have hz : ∑ a, v a = 0 := by simpa using he Finset.univ
  apply le_antisymm
  · apply totalVariationDistance_le_of_forall
    intro s _hs
    let t := Finset.univ.filter (fun a => a∈s)
    let tc := Finset.univ.filter (fun a => a∉s)
    have hco : (t : Set A) = s := by ext a; simp [t]
    have hzero : (∑ a∈t, v a)+(∑ a∈tc, v a) = 0 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a∈s) v).trans hz
    have habs : (∑ a∈t, |v a|)+(∑ a∈tc, |v a|) = ∑ a, |v a| :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a∈s) (fun a => |v a|)
    have hc : |∑ a∈tc, v a| = |∑ a∈t, v a| := by
      rw [show (∑ a∈tc, v a) = -(∑ a∈t, v a) by linarith,abs_neg]
    have h1 := Finset.abs_sum_le_sum_abs v t
    have h2 := Finset.abs_sum_le_sum_abs v tc
    rw [hc] at h2
    have hgap : P.real s-Q.real s = ∑ a∈t, v a := by rw [← hco]; exact (he t).symm
    rw [hgap]
    change |∑ a∈t, v a| ≤ (∑ a, |v a|)/2
    linarith
  · have h := DiffusionLower.Revision20261203.finite_tv_controls_discrete_L1 P Q
    unfold variation
    linarith

theorem atom_mass_sum (P : Measure A) [IsProbabilityMeasure P] : (∑ a, P.real {a}) = 1 := by
  simp only [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

open Classical in
theorem finite_event_mass (P : Measure A) [IsProbabilityMeasure P] (s : Set A) :
    P.real s = ∑ a, if a∈s then P.real {a} else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  simp

omit [Fintype A] [MeasurableSingletonClass A] in
theorem product_atom_mass (J : ℕ) (P : Measure A) [IsProbabilityMeasure P] (z : Fin J → A) :
    (Measure.pi (fun _ : Fin J => P)).real {z} = likelihood J (fun a => P.real {a}) z := by
  unfold Measure.real likelihood
  rw [Measure.pi_singleton,ENNReal.toReal_prod]

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
