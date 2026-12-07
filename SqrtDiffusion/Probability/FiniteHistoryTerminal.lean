import SqrtDiffusion.Probability.FiniteHistory

/-!
# Terminal marginal of a homogeneous finite history

The history is the repository's actual `finiteHistoryLaw`. The proof follows its
`compProd` successor and the `IicProdIoc` append map. Only the terminal marginal
is identified; this does not identify a joint history of an external executor.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace SqrtDiffusion.FiniteHistoryTerminal

variable {S : Type*} [MeasurableSpace S]

abbrev History (S : Type*) (n : ℕ) := Iic n → S

def last (n : ℕ) (a : History S n) : S := a ⟨n, mem_Iic.mpr le_rfl⟩

def initialHistory (x : S) : History S 0 := fun _ => x

theorem measurable_last (n : ℕ) : Measurable (last (S := S) n) :=
  measurable_pi_apply _

theorem measurable_initialHistory : Measurable (initialHistory (S := S)) :=
  Measurable.of_eval fun _ => measurable_id

def historyKernel (K : Kernel S S) (n : ℕ) : Kernel (History S n) S :=
  K.comap (last n) (measurable_last n)

instance historyKernel_isMarkov (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (historyKernel K n) := by
  unfold historyKernel
  infer_instance

/-- The last coordinate of the actual finite history has the iterated transition law. -/
theorem finiteHistoryLaw_map_last (μ : Measure S) [IsProbabilityMeasure μ]
    (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    (finiteHistoryLaw (X := fun _ => S) (μ.map initialHistory) (historyKernel K) n).map (last n) =
      (K ^ n) ∘ₘ μ := by
  let : IsProbabilityMeasure (μ.map initialHistory) :=
    (Measure.isProbabilityMeasure_map_iff measurable_initialHistory.aemeasurable).mpr
      inferInstance
  induction n with
  | zero =>
      rw [finiteHistoryLaw_zero,
        Measure.map_map (measurable_last 0) measurable_initialHistory]
      simp [last, initialHistory, Function.comp_def]
      exact Measure.id_comp.symm
  | succ n ih =>
      let e := MeasurableEquiv.piSingleton (X := fun _ => S) n
      let j := MeasurableEquiv.IicProdIoc (X := fun _ => S) n.le_succ
      let : IsMarkovKernel ((historyKernel K n).map e) :=
        Kernel.IsMarkovKernel.map _ e.measurable
      have hp : last (S := S) (n + 1) ∘ j = e.symm ∘ Prod.snd := by
        ext
        simp [last, j, e, MeasurableEquiv.IicProdIoc,
          MeasurableEquiv.piSingleton]
      rw [finiteHistoryLaw_succ]
      change (((finiteHistoryLaw (X := fun _ => S) (μ.map initialHistory) (historyKernel K) n) ⊗ₘ
        ((historyKernel K n).map e)).map j).map (last (n + 1)) = _
      rw [Measure.map_map (measurable_last (n + 1)) j.measurable, hp,
        ← Measure.map_map e.symm.measurable measurable_snd]
      change ((finiteHistoryLaw (X := fun _ => S) (μ.map initialHistory) (historyKernel K) n ⊗ₘ
        ((historyKernel K n).map e)).snd).map e.symm = _
      rw [Measure.snd_compProd, Measure.map_comp _ _ e.symm.measurable,
        ← Kernel.map_comp_right _ e.measurable e.symm.measurable]
      simp only [MeasurableEquiv.symm_comp_self, Kernel.map_id]
      rw [historyKernel, ← Kernel.comp_deterministic_eq_comap,
        ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ih,
        Measure.comp_assoc, pow_succ']
      rfl

end SqrtDiffusion.FiniteHistoryTerminal
