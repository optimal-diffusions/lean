import SqrtDiffusion.Probability.FiniteHistoryTerminal
import SqrtDiffusion.Simulation.NestedOneCoinSubdivisionKernel

/-!
# Finite-history terminal marginal of actual one-coin subdivision

The reference history retains the original label, absolute clock, and endpoint.
Its last marginal is the actual subdivision endpoint under the original label
law and independent local seeds. The typed Corrector theorem uses the existing
literal executor law, including its fallback endpoint. These are terminal-only
identities, without a target-history or full execution-record identification.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.FiniteHistoryTerminal

namespace SqrtDiffusion.Simulation.OneCoin

variable {L : Type*} [MeasurableSpace L]

/-- The existing retained local endpoint kernel is Markov after advancing the clock. -/
private theorem subdivisionStepKernel_isMarkov (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) : IsMarkovKernel (subdivisionStepKernel d M f eta δ) := by
  let :=  retainedParameterizedKernel_isMarkov d M f eta
    (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
    (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
    (hδ.comp measurable_fst.fst) measurable_snd
  exact Kernel.IsMarkovKernel.map _ (measurable_subdivisionStateUpdate d hδ)

/-- The repository's finite history on the complete retained subdivision state. -/
def subdivisionHistoryLaw (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (μ : Measure L) (a0 : L → ℝ) (x0 : L → E d)
    (n : ℕ) : Measure (History (SubdivisionState d L) n) :=
  finiteHistoryLaw (X := fun _ => SubdivisionState d L) ((μ.map (subdivisionInitialState d a0 x0)).map initialHistory)
    (historyKernel (subdivisionStepKernel d M f eta δ)) n

private theorem subdivisionHistoryLaw_map_last_eq_bind (d M : ℕ)
    (f : L → ℝ → E d → E d) (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (μ : Measure L) [IsProbabilityMeasure μ]
    (a0 : L → ℝ) (x0 : L → E d) (ha0 : Measurable a0) (hx0 : Measurable x0)
    (n : ℕ) :
    (subdivisionHistoryLaw d M f eta δ μ a0 x0 n).map (last n) =
      μ.bind (fun label => subdivisionKernel d M f eta δ n
        (subdivisionInitialState d a0 x0 label)) := by
  have hi : Measurable (subdivisionInitialState d a0 x0) :=
    (measurable_id.prodMk ha0).prodMk hx0
  let : IsProbabilityMeasure (μ.map (subdivisionInitialState d a0 x0)) :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
  let :=  subdivisionStepKernel_isMarkov d M f eta δ hf hδ
  rw [subdivisionHistoryLaw, finiteHistoryLaw_map_last]
  exact SqrtDiffusion.Algorithm.Execution.dispatch_bind_map μ
    (subdivisionInitialState d a0 x0) hi (subdivisionKernel d M f eta δ n)
    (subdivisionKernel d M f eta δ n).measurable

/-- The terminal marginal equals the literal subdivision endpoint under its original seeds. -/
theorem subdivisionHistoryLaw_map_last (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (μ : Measure L) [IsProbabilityMeasure μ]
    (a0 : L → ℝ) (x0 : L → E d) (ha0 : Measurable a0) (hx0 : Measurable x0)
    (n : ℕ) :
    (subdivisionHistoryLaw d M f eta δ μ a0 x0 n).map (last n) =
      (μ.prod (subdivisionSeedLaw d M n)).map
        (fun z => subdivisionEndpoint d M n f eta δ
          (subdivisionInitialState d a0 x0 z.1) z.2) := by
  rw [subdivisionHistoryLaw_map_last_eq_bind d M f eta δ hf hδ μ a0 x0 ha0 hx0 n,
    subdivisionEndpoint_retained_law d M f eta δ hf hδ μ a0 x0 ha0 hx0 n]

open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-- The same terminal identity for the actual typed subdivision oracle run. -/
theorem executeSubdivisionOracle_finiteHistory_terminal_law (d M : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1)) (hδ : Measurable δ)
    (μ : Measure L) [IsProbabilityMeasure μ] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (n : ℕ) :
    (subdivisionHistoryLaw d M (fun label u y => (run score (drift label u y)).1)
      eta δ μ a0 x0 n).map (last n) =
      (μ.prod (subdivisionSeedLaw d M n)).map (fun v =>
        ((v.1, a0 v.1 + (n : ℝ) * δ v.1),
          (run score (executeSubdivisionOracle d M n (drift v.1)
            eta (δ v.1) (a0 v.1) (x0 v.1) v.2)).1.1)) := by
  rw [subdivisionHistoryLaw_map_last d M _ eta δ hf hδ μ a0 x0 ha0 hx0 n]
  congr 1
  funext v
  rw [run_executeSubdivisionOracle]
  rfl

/-- The actual CorrectorV3 executor keeps the entire original label and absolute clock. -/
theorem correctorSubdivisionOracle_finiteHistory_terminal_law (d M : ℕ) {J : ℕ}
    (hJ : 2 ≤ J) (s h eta R : ℝ) (z mean : L → E d)
    (stored : L → CorrectorStored J (Fin d)) (score : ℝ → E d → E d)
    (hz : Measurable z) (hmean : Measurable mean) (hstored : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) (δ : L → ℝ) (hδ : Measurable δ)
    (μ : Measure L) [IsProbabilityMeasure μ] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (n : ℕ) :
    (subdivisionHistoryLaw d M
      (CorrectorV3.stateDrift hJ s h eta R z mean stored score) eta δ μ a0 x0 n).map
        (last n) =
      (μ.prod (subdivisionSeedLaw d M n)).map (fun v =>
        ((v.1, a0 v.1 + (n : ℝ) * δ v.1),
          (run score (correctorSubdivisionOracle d M n hJ s h eta R
            (z v.1) (mean v.1) (stored v.1) (δ v.1) (a0 v.1) (x0 v.1) v.2)).1.1)) := by
  rw [subdivisionHistoryLaw_map_last_eq_bind d M _ eta δ
    (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score
      hz hmean hstored hscore) hδ μ a0 x0 ha0 hx0 n,
    correctorSubdivisionOracle_retained_endpoint_law d M hJ s h eta R z mean stored score
      hz hmean hstored hscore δ hδ μ a0 x0 ha0 hx0 n]

end SqrtDiffusion.Simulation.OneCoin
