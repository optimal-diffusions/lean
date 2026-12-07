import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite independent seeds and chronological kernel iteration

The deterministic recursion consumes the first seed, advances the complete
state, and then consumes the remaining seeds. Its pushforward of the original
finite product is the existing kernel power, whenever the one-step kernel is
the seed pushforward. Labels and clocks may be retained inside the state.

Only measurable spaces and a probability seed law are needed. These generic
identities do not assert a full execution-record or physical-trace law.
-/

noncomputable section

namespace SqrtDiffusion.Simulation.FiniteSeedIteration
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution

universe u v
variable {S : Type u} {Q : Type v} [MeasurableSpace S] [MeasurableSpace Q]

/-- Consume the supplied seeds in increasing `Fin` order. -/
def run (T : S → Q → S) : (k : ℕ) → S → (Fin k → Q) → S
  | 0, s, _ => s
  | k + 1, s, q => run T k (T s (q 0)) (fun i => q i.succ)

theorem measurable_run (T : S → Q → S)
    (hT : Measurable (Function.uncurry T)) (k : ℕ) :
    Measurable (fun p : S × (Fin k → Q) => run T k p.1 p.2) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
      exact ih.comp ((hT.comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd))).prodMk
          (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd))

/-- The literal independent seed product gives the chronological kernel power.
The representation premise identifies only the local, one-step kernel. -/
theorem map_run_eq_pow (T : S → Q → S)
    (hT : Measurable (Function.uncurry T))
    (ν : Measure Q) [IsProbabilityMeasure ν]
    (κ : Kernel S S) (hκ : ∀ s, κ s = ν.map (T s)) (k : ℕ) (s : S) :
    (Measure.pi (fun _ : Fin k => ν)).map (run T k s) = (κ ^ k) s := by
  induction k generalizing s with
  | zero =>
      change (Measure.pi (fun _ : Fin 0 => ν)).map (fun _ => s) = Measure.dirac s
      simp only [Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Q) 0
      let F : Q × (Fin k → Q) → S := fun p => run T k (T s p.1) p.2
      have hTs : Measurable (T s) := hT.comp measurable_prodMk_left
      have hF : Measurable F :=
        (measurable_run T hT k).comp ((hTs.comp measurable_fst).prodMk measurable_snd)
      have he : (Measure.pi (fun _ : Fin (k + 1) => ν)).map e =
          ν.prod (Measure.pi (fun _ : Fin k => ν)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).map_eq
      calc
        (Measure.pi (fun _ : Fin (k + 1) => ν)).map (run T (k + 1) s) =
            ((Measure.pi (fun _ : Fin (k + 1) => ν)).map e).map F := by
          rw [Measure.map_map hF e.measurable]
          rfl
        _ = (ν.prod (Measure.pi (fun _ : Fin k => ν))).map F := by rw [he]
        _ = ν.bind (fun q =>
            (Measure.pi (fun _ : Fin k => ν)).map (fun qs => run T k (T s q) qs)) :=
          dispatch_prod_map _ _ F hF
        _ = ν.bind (fun q => (κ ^ k) (T s q)) := by
          congr 1
          funext q
          exact ih (T s q)
        _ = (ν.map (T s)).bind (κ ^ k) :=
          (dispatch_bind_map ν (T s) hTs (κ ^ k) (κ ^ k).measurable).symm
        _ = (κ ^ (k + 1)) s := by
          rw [← hκ s, pow_succ]
          rfl

/-- The same identity retains an arbitrary original initial measure. -/
theorem prod_map_run_eq_bind_pow (T : S → Q → S)
    (hT : Measurable (Function.uncurry T))
    (ν : Measure Q) [IsProbabilityMeasure ν]
    (κ : Kernel S S) (hκ : ∀ s, κ s = ν.map (T s)) (k : ℕ) (μ : Measure S) :
    (μ.prod (Measure.pi (fun _ : Fin k => ν))).map
      (fun p => run T k p.1 p.2) = μ.bind (κ ^ k) := by
  rw [dispatch_prod_map _ _ _ (measurable_run T hT k)]
  congr 1
  funext s
  exact map_run_eq_pow T hT ν κ hκ k s

end SqrtDiffusion.Simulation.FiniteSeedIteration
