import Mathlib.Probability.Process.Stopping

/-! Progressive event splicing at a stopping time, including the exit graph.
No right-continuity or completion of the filtration is assumed. -/
noncomputable section
namespace SqrtDiffusion.Probability
open MeasureTheory ProbabilityTheory Set
variable {I Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Global eventwise splice; progressivity is a theorem under pre-exit agreement. -/
def eventSplice (A : Set Ω) (theta psi : I → Ω → E) (t : I) (omega : Ω) : E := by
  classical
  exact if omega ∈ A then theta t omega else psi t omega

variable [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
  [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I]

/-- A stopped event can be used to splice progressive fields that coincide
strictly before the stopping time. Equality on the exit graph is unnecessary. -/
theorem isProgressive_eventSplice (F : Filtration I (inferInstance : MeasurableSpace Ω))
    (tau : Ω → WithTop I) (htau : IsStoppingTime F tau)
    (A : Set Ω) (hA : MeasurableSet[htau.measurableSpace] A)
    (theta psi : I → Ω → E) (htheta : IsProgressive F theta)
    (hpsi : IsProgressive F psi)
    (hbefore : ∀ (t : I) omega, (t : WithTop I) < tau omega → theta t omega = psi t omega) :
    IsProgressive F (eventSplice A theta psi) := by
  classical
  intro u
  let : MeasurableSpace Ω := F u
  have hcap : Measurable (fun omega => min (tau omega) (u : WithTop I)) :=
    (htau.min_const u).measurable_of_le (fun _ => min_le_right _ _)
  have hAu : MeasurableSet (A ∩ {omega | tau omega ≤ (u : WithTop I)}) := hA.2 u
  have hgraph : MeasurableSet {p : Iic u × Ω |
      min (tau p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I)} :=
    measurableSet_le (hcap.comp measurable_snd)
      ((measurable_subtype_coe.comp measurable_fst).withTop_coe)
  have hB : MeasurableSet {p : Iic u × Ω | p.2 ∈ A ∧ tau p.2 ≤ (p.1.1 : WithTop I)} := by
    have he : {p : Iic u × Ω | p.2 ∈ A ∧ tau p.2 ≤ (p.1.1 : WithTop I)} =
        (Prod.snd ⁻¹' (A ∩ {omega | tau omega ≤ (u : WithTop I)})) ∩
          {p : Iic u × Ω | min (tau p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I)} := by
      ext p
      constructor
      · rintro ⟨ha, ht⟩
        have htu : tau p.2 ≤ (u : WithTop I) :=
          ht.trans (WithTop.coe_le_coe.mpr p.1.property)
        exact ⟨⟨ha, htu⟩, (min_le_left _ _).trans ht⟩
      · rintro ⟨⟨ha, htu⟩, ht⟩
        change tau p.2 ≤ (u : WithTop I) at htu
        change min (tau p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I) at ht
        exact ⟨ha, by simpa only [min_eq_left htu] using ht⟩
    rw [he]
    exact (hAu.preimage measurable_snd).inter hgraph
  have hm : Measurable (fun p : Iic u × Ω =>
      if p.2 ∈ A ∧ tau p.2 ≤ (p.1.1 : WithTop I) then theta p.1 p.2 else psi p.1 p.2) :=
    (htheta u).ite hB (hpsi u)
  convert hm using 1
  funext p
  by_cases ha : p.2 ∈ A
  · by_cases ht : tau p.2 ≤ (p.1.1 : WithTop I)
    · simp [eventSplice, ha, ht]
    · simp [eventSplice, ha, ht, hbefore p.1 p.2 (lt_of_not_ge ht)]
  · simp [eventSplice, ha]

end SqrtDiffusion.Probability

namespace SqrtDiffusion.Probability
open Set
/-- The global splice keeps the larger of the two deterministic bounds. -/
theorem norm_eventSplice_le {I Ω E : Type*} [NormedAddCommGroup E]
    (A : Set Ω) (theta psi : I → Ω → E) {K L : ℝ}
    (htheta : ∀ t omega, ‖theta t omega‖ ≤ K)
    (hpsi : ∀ t omega, ‖psi t omega‖ ≤ L) (t : I) (omega : Ω) :
    ‖eventSplice A theta psi t omega‖ ≤ max K L := by
  by_cases h : omega ∈ A
  · simpa only [eventSplice, ite_eq_left h] using (htheta t omega).trans (le_max_left K L)
  · simpa only [eventSplice, ite_eq_right h] using (hpsi t omega).trans (le_max_right K L)
end SqrtDiffusion.Probability
