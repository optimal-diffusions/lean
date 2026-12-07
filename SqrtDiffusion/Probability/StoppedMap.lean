import SqrtDiffusion.Probability.StoppingComparison

/-!
# Stopped-history maps preserving a recorded flag

The stopped law is a measurable pushforward. The map fixes no-stop histories
and cannot turn a stopped history into a no-stop history, which proves the
full-history restriction agreement used by the analytic comparison.

A finite stopping-rule implementation must supply its measurable truncation
map and connect its absorbing transition kernels to this pushforward law.
-/

open MeasureTheory

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]

theorem restrict_map_eq_of_fixed (P : Measure Ω) (f : Ω → Ω) (hf : Measurable f)
    (s : Set Ω) (hs : MeasurableSet s)
    (hfix : ∀ x ∈ s, f x = x) (hflag : ∀ x, f x ∈ s ↔ x ∈ s) :
    (P.map f).restrict s = P.restrict s := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply hf (hA.inter hs), Measure.restrict_apply hA]
  congr 1
  ext x
  constructor
  · rintro ⟨hxA, hxs⟩
    have hx := (hflag x).mp hxs
    exact ⟨by simpa only [hfix x hx] using hxA, hx⟩
  · rintro ⟨hxA, hxs⟩
    simpa only [Set.mem_preimage, Set.mem_inter_iff, hfix x hxs] using And.intro hxA hxs

/-- Apply a truncation to flagged histories, retaining the flag and fixing all other histories. -/
def censorFlagged (c : Ω → Ω) (x : Ω × Bool) : Ω × Bool :=
  (if x.2 then c x.1 else x.1, x.2)

theorem measurable_censorFlagged (c : Ω → Ω) (hc : Measurable c) :
    Measurable (censorFlagged c) := by
  unfold censorFlagged
  exact ((hc.comp measurable_fst).piecewise
    (measurable_snd (measurableSet_singleton true)) measurable_fst).prodMk measurable_snd

theorem censorFlagged_restrict_noStop (P : Measure (Ω × Bool))
    (c : Ω → Ω) (hc : Measurable c) :
    (P.map (censorFlagged c)).restrict {x | x.2 = false} = P.restrict {x | x.2 = false} := by
  apply restrict_map_eq_of_fixed P _ (measurable_censorFlagged c hc)
    {x | x.2 = false} (measurable_snd (measurableSet_singleton false))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases x with ⟨x, b⟩
    cases b <;> simp_all [censorFlagged]
  · intro x
    rfl

/-- Constant-three comparison for a concrete flag-preserving stopped-history map. -/
theorem squaredHellinger_le_three_censorFlagged (P Q : Measure (Ω × Bool))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c : Ω → Ω) (hc : Measurable c) :
    squaredHellinger P Q ≤ 3 * P.real {x | x.2 = true} +
      3 * squaredHellinger (P.map (censorFlagged c)) (Q.map (censorFlagged c)) := by
  have h := squaredHellinger_le_three_of_restrict_eq P Q
    (P.map (censorFlagged c)) (Q.map (censorFlagged c))
    {x | x.2 = false} (measurable_snd (measurableSet_singleton false))
    (censorFlagged_restrict_noStop P c hc).symm (censorFlagged_restrict_noStop Q c hc).symm
  have heq : {x : Ω × Bool | x.2 = false}ᶜ = {x | x.2 = true} := by
    ext x
    cases x.2 <;> simp
  simpa only [heq] using h

end SqrtDiffusion
