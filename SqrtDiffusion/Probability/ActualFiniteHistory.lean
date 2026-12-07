import SqrtDiffusion.Probability.FiniteHistory
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Lemmas

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

/-- The complete observed history, in the coordinates used by `finiteHistoryLaw`. -/
def observedHistory (Y : (n : ℕ) → Ω → X n) (n : ℕ) (ω : Ω) :
    Π i : Iic n, X i := fun i => Y i ω

@[fun_prop]
theorem measurable_observedHistory (Y : (n : ℕ) → Ω → X n)
    (hY : ∀ n, Measurable (Y n)) (n : ℕ) : Measurable (observedHistory Y n) :=
  Measurable.of_eval (fun i => hY i)

variable [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]

noncomputable def observedHistoryKernel (ν : Measure Ω) [IsFiniteMeasure ν]
    (Y : (n : ℕ) → Ω → X n) (n : ℕ) :
    Kernel (Π i : Iic n, X i) (X (n + 1)) :=
  condDistrib (Y (n + 1)) (observedHistory Y n) ν

instance observedHistoryKernel_isMarkov (ν : Measure Ω) [IsFiniteMeasure ν]
    (Y : (n : ℕ) → Ω → X n) (n : ℕ) :
    IsMarkovKernel (observedHistoryKernel ν Y n) := by
  unfold observedHistoryKernel
  infer_instance

/-- Disintegration identifies the actual history law without a Markov assumption. -/
theorem map_observedHistory_eq_finiteHistoryLaw (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : (n : ℕ) → Ω → X n) (hY : ∀ n, Measurable (Y n)) (n : ℕ) :
    ν.map (observedHistory Y n) =
      finiteHistoryLaw (ν.map (observedHistory Y 0)) (observedHistoryKernel ν Y) n := by
  have hA := measurable_observedHistory Y hY
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finiteHistoryLaw_succ, ← ih, Measure.compProd_map]
    · rw [observedHistoryKernel, compProd_map_condDistrib (hA n).aemeasurable
        (hY (n + 1)).aemeasurable]
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map ((MeasurableEquiv.IicProdIoc n.le_succ).measurable.comp
          (measurable_id.prodMap (MeasurableEquiv.piSingleton n).measurable))
          ((hA n).prodMk (hY (n + 1)))]
      congr 1
      funext ω i
      simp only [Function.comp_apply, Prod.map_apply, id_eq,
        MeasurableEquiv.coe_IicProdIoc, IicProdIoc, observedHistory]
      split_ifs with h
      · rfl
      · have hi : i.val = n + 1 := by
          have := mem_Iic.mp i.property
          omega
        rcases i with ⟨i, hi0⟩
        dsimp at hi
        subst i
        rfl
    · exact (MeasurableEquiv.piSingleton n).measurable

end SqrtDiffusion
