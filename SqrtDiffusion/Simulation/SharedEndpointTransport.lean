import SqrtDiffusion.Simulation.SharedEndpointGeometry

/-!
Elementary dependent finite-product transports, derived from rectangles.
The rectangle proof of `dependentPiProdEquiv_preserving` adapts Mathlib's
`measurePreserving_arrowProdEquivProdArrow` to dependent coordinate types.
Original file: Mathlib/MeasureTheory/Constructions/Pi.lean, copyright (c) 2020
Floris van Doorn, Apache 2.0. Pinned revision:
d13f23b723b8a846827a245b89c10fc7d3f11612.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Split a dependent family of pairs without duplicating any coordinate. -/
def dependentPiProdEquiv {ι : Type*} (A B : ι → Type*)
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    ((i : ι) → A i × B i) ≃ᵐ ((i : ι) → A i) × ((i : ι) → B i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun f : (i : ι) → A i × B i => (fun i => (f i).1, fun i => (f i).2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ((i : ι) → A i) × ((i : ι) → B i) => fun i => (p.1 i,p.2 i))
    fun_prop

lemma dependentPiProdEquiv_preserving {ι : Type*} [Fintype ι]
    {A B : ι → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : (i : ι) → Measure (A i)) (ν : (i : ι) → Measure (B i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (dependentPiProdEquiv A B) (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(dependentPiProdEquiv A B).measurable, ?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    have hpre : (dependentPiProdEquiv A B) ⁻¹' (univ.pi s ×ˢ univ.pi t) =
        (univ.pi fun i => s i ×ˢ t i) := by
      ext f
      simp [dependentPiProdEquiv, Set.mem_pi, forall_and]
    rw [hpre]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

/-- Product densities for a genuinely dependent finite family. -/
lemma dependentPi_withDensity {n : ℕ} {A : Fin n → Type*}
    [∀ i, MeasurableSpace (A i)] (μ : (i : Fin n) → Measure (A i))
    [∀ i, SigmaFinite (μ i)] (f : (i : Fin n) → A i → ℝ≥0∞)
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] (hf : ∀ i, Measurable (f i)) :
    (Measure.pi fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun a => ∏ i, f i (a i)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [show (fun _ : (i : Fin 0) → A i => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    exact congrArg Measure.pi (Subsingleton.elim _ _)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove A 0
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm
    have hν := (measurePreserving_piFinSuccAbove (fun i => (μ i).withDensity (f i)) 0).symm
    rw [← hν.map_eq]
    rw [ih (fun j => μ (Fin.succAbove 0 j)) (fun j => f (Fin.succAbove 0 j))
      (fun j => hf (Fin.succAbove 0 j))]
    rw [prod_withDensity (hf 0) (by fun_prop)]
    rw [Channel.map_withDensity_equiv _ e.symm _ (by fun_prop)]
    rw [hμ.map_eq]
    congr 1
    funext a
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.prod_univ_succ]
    rfl

end SqrtDiffusion.Simulation
