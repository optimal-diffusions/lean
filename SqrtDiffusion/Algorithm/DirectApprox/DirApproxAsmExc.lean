import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Basic

/-!
# First-exception decomposition (generic), for the end-to-end assembly of `prop:predictor-certificate`

Manuscript: `predictor_approximate_scores.tex`, "Exceptional events" before the statement of
`prop:predictor-certificate`: *before the first exception* means on the retained histories, where the first exception
is the first failure (in the order of computation) of a localization bound, a prescribed score error bound or an
accepted-test conclusion.  Plan: `docs/implementation/T5-assembly.md`.

A *stage* `t` of a finite linearly ordered family has `reach t` (the stage is reached; every earlier stage was
passed), `side t` (the side conditions of the stage hold), `bad t` (the stage is a false decision: decision
`true` while its conclusion fails).  `AsmGood` is the set of histories on which every reached stage satisfies its
side conditions and is not a false decision; `AsmRetained t` is "reached, and every earlier stage is good".  The
only lemma is the minimal-stage argument: a history that is not good has a first bad stage, at which it is retained.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

section Generic

variable {T Ω : Type*} [LinearOrder T] [Finite T]

/-- Histories on which every reached stage satisfies its side conditions and is not a false decision. -/
def AsmGood (reach side bad : T → Set Ω) : Set Ω :=
  {q | ∀ t, q ∈ reach t → q ∈ side t ∧ q ∉ bad t}

/-- Histories that reach the stage `t` with every earlier stage good (no earlier exception). -/
def AsmRetained (reach side bad : T → Set Ω) (t : T) : Set Ω :=
  reach t ∩ {q | ∀ u < t, q ∈ side u ∧ q ∉ bad u}

/-- **Minimal-stage argument.**  A history that is not good is retained at some stage `t` at which it either
violates the side conditions or is a false decision.  `hmono`: reaching a stage means reaching all earlier ones. -/
theorem asm_not_good {reach side bad : T → Set Ω} (hmono : ∀ u t, u < t → reach t ⊆ reach u) {q : Ω}
    (hq : q ∉ AsmGood reach side bad) :
    ∃ t, q ∈ AsmRetained reach side bad t ∧ (q ∉ side t ∨ q ∈ bad t) := by
  classical
  have hne : {t | q ∈ reach t ∧ ¬ (q ∈ side t ∧ q ∉ bad t)}.Nonempty := by
    by_contra hempty
    apply hq
    intro t ht
    by_contra hc
    exact hempty ⟨t, ht, hc⟩
  obtain ⟨t, ⟨htr, htc⟩, hmin⟩ := (Set.toFinite _).exists_minimal hne
  refine ⟨t, ⟨htr, fun u hu => ?_⟩, ?_⟩
  · by_contra hc
    exact absurd (hmin ⟨hmono u t hu htr, hc⟩ hu.le) (not_le.2 hu)
  · by_contra h'
    exact htc ⟨not_not.1 fun hs => h' (Or.inl hs), fun hb => h' (Or.inr hb)⟩

/-- A history that is not good is retained at a stage where it violates the localization, or the score
conditions with the localization holding, or is a false decision with both holding. -/
theorem asm_not_good_split {reach loc score bad : T → Set Ω}
    (hmono : ∀ u t, u < t → reach t ⊆ reach u) {q : Ω}
    (hq : q ∉ AsmGood reach (fun t => loc t ∩ score t) bad) :
    ∃ t, q ∈ AsmRetained reach (fun t => loc t ∩ score t) bad t ∧
      (q ∉ loc t ∨ (q ∈ loc t ∧ q ∉ score t) ∨ (q ∈ loc t ∧ q ∈ score t ∧ q ∈ bad t)) := by
  obtain ⟨t, ht, hc⟩ := asm_not_good hmono hq
  refine ⟨t, ht, ?_⟩
  by_cases hl : q ∈ loc t
  · by_cases hs : q ∈ score t
    · rcases hc with hc | hc
      · exact absurd ⟨hl, hs⟩ hc
      · exact Or.inr (Or.inr ⟨hl, hs, hc⟩)
    · exact Or.inr (Or.inl ⟨hl, hs⟩)
  · exact Or.inl hl

end Generic

end SqrtDiffusion.Algorithm.DirectApprox
