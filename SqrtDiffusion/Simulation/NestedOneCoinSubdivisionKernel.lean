import SqrtDiffusion.Simulation.NestedOneCoinCorrectorSubdivision
import SqrtDiffusion.Simulation.NestedOneCoinKernel
import SqrtDiffusion.Simulation.FiniteSeedIteration
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Endpoint law of literal one-coin subdivision

The state retains the complete original label and absolute clock. Each step uses
Tod's actual retained parameterized endpoint kernel and then advances the clock.
The source law is exactly the independent `Fin k` product of the existing local
seed law. The conclusions concern endpoints, not full records or physical traces.
No positivity, validity, acceptance or query-domain premise belongs to this law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Simulation.OneCoin

abbrev SubdivisionState (d : ℕ) (L : Type*) := (L × ℝ) × E d

variable {L : Type*} [MeasurableSpace L]

/-- Exactly one independent original local seed for every supplied interval. -/
def subdivisionSeedLaw (d M k : ℕ) : Measure (Fin k → Seed d M) :=
  Measure.pi (fun _ : Fin k => seedLaw d M)

/-- Advance the absolute clock and keep the original label after the local output. -/
def subdivisionStateUpdate (d : ℕ) (δ : L → ℝ)
    (z : SubdivisionState d L × E d) : SubdivisionState d L :=
  ((z.1.1.1, z.1.1.2 + δ z.1.1.1), z.2)

/-- The actual Tod endpoint kernel with its retained state and advanced clock. -/
def subdivisionStepKernel (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) : Kernel (SubdivisionState d L) (SubdivisionState d L) :=
  (retainedParameterizedKernel d M f eta
    (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
    (fun p => δ p.1.1) Prod.snd).map (subdivisionStateUpdate d δ)

/-- The head transition executes first; the tail receives its actual returned endpoint. -/
def subdivisionKernel (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (k : ℕ) :
    Kernel (SubdivisionState d L) (SubdivisionState d L) :=
  (subdivisionStepKernel d M f eta δ) ^ k

/-- Literal subdivision endpoint together with the unchanged label and final clock. -/
def subdivisionEndpoint (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (p : SubdivisionState d L)
    (q : Fin k → Seed d M) : SubdivisionState d L :=
  ((p.1.1, p.1.2 + (k : ℝ) * δ p.1.1),
    (subdivision d M (f p.1.1) eta (δ p.1.1) p.1.2 p.2 (List.ofFn q)).1)

/-- No coordinates of the original label are dropped or assumed independent. -/
def subdivisionInitialState (d : ℕ) (a0 : L → ℝ) (x0 : L → E d)
    (label : L) : SubdivisionState d L :=
  ((label, a0 label), x0 label)

/-- The literal one-step random update on the retained state. -/
def subdivisionStep (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (p : SubdivisionState d L) (q : Seed d M) :
    SubdivisionState d L :=
  subdivisionStateUpdate d δ (p,
    (execute d M (fun u y => f p.1.1 (p.1.2 + u) y) eta (δ p.1.1) p.2 q).2.1)

theorem measurable_subdivisionStateUpdate (d : ℕ) {δ : L → ℝ} (hδ : Measurable δ) :
    Measurable (subdivisionStateUpdate d δ) :=
  (measurable_fst.fst.fst.prodMk
    (measurable_fst.fst.snd.add (hδ.comp measurable_fst.fst.fst))).prodMk measurable_snd

theorem measurable_subdivisionStep (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) :
    Measurable (Function.uncurry (subdivisionStep d M f eta δ)) := by
  exact (measurable_subdivisionStateUpdate d hδ).comp
    (measurable_fst.prodMk (measurable_parameterizedOutput d M f eta
      (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
      (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
      (hδ.comp measurable_fst.fst) measurable_snd))

/-- Every row is the unchanged local seed law applied to the literal total step. -/
theorem subdivisionStepKernel_apply_seed (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (p : SubdivisionState d L) :
    subdivisionStepKernel d M f eta δ p =
      (seedLaw d M).map (subdivisionStep d M f eta δ p) := by
  rw [subdivisionStepKernel,
    Kernel.map_apply _ (measurable_subdivisionStateUpdate d hδ),
    retainedParameterizedKernel_apply_seed d M f eta
      (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
      (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
      (hδ.comp measurable_fst.fst) measurable_snd]
  rw [Measure.map_map (measurable_subdivisionStateUpdate d hδ)]
  · rfl
  · exact measurable_const.prodMk
      ((measurable_parameterizedOutput d M f eta
        (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
        (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
        (hδ.comp measurable_fst.fst) measurable_snd).comp measurable_prodMk_left)

omit [MeasurableSpace L] in
@[simp] theorem subdivisionEndpoint_zero (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (p : SubdivisionState d L) (q : Fin 0 → Seed d M) :
    subdivisionEndpoint d M 0 f eta δ p q = p := by
  simp [subdivisionEndpoint, subdivision]

omit [MeasurableSpace L] in
/-- The actual returned endpoint, including fallback, is the next initial state. -/
theorem subdivisionEndpoint_succ (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (p : SubdivisionState d L)
    (q : Fin (k + 1) → Seed d M) :
    subdivisionEndpoint d M (k + 1) f eta δ p q =
      subdivisionEndpoint d M k f eta δ (subdivisionStep d M f eta δ p (q 0))
        (Fin.tail q) := by
  simp only [subdivisionEndpoint, List.ofFn_succ, subdivision, subdivisionStep,
    subdivisionStateUpdate]
  congr 2
  push_cast
  ring

omit [MeasurableSpace L] in
/-- The finite random-map iterator is exactly the existing literal subdivision. -/
theorem subdivisionEndpoint_eq_run (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ) (p : SubdivisionState d L) (q : Fin k → Seed d M) :
    subdivisionEndpoint d M k f eta δ p q =
      FiniteSeedIteration.run (subdivisionStep d M f eta δ) k p q := by
  induction k generalizing p with
  | zero => simp only [subdivisionEndpoint_zero, FiniteSeedIteration.run]
  | succ k ih =>
      rw [subdivisionEndpoint_succ, FiniteSeedIteration.run]
      exact ih _ _

/-- Joint endpoint measurability follows from Tod's literal local map. -/
theorem measurable_subdivisionEndpoint (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) :
    Measurable (fun z : SubdivisionState d L × (Fin k → Seed d M) =>
      subdivisionEndpoint d M k f eta δ z.1 z.2) := by
  simpa only [subdivisionEndpoint_eq_run] using
    FiniteSeedIteration.measurable_run (subdivisionStep d M f eta δ)
      (measurable_subdivisionStep d M f eta δ hf hδ) k

/-- Original independent seeds give the iterated actual parameterized kernel. -/
theorem subdivisionEndpoint_law (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (k : ℕ) (p : SubdivisionState d L) :
    (subdivisionSeedLaw d M k).map (subdivisionEndpoint d M k f eta δ p) =
      subdivisionKernel d M f eta δ k p := by
  rw [show subdivisionEndpoint d M k f eta δ p =
    FiniteSeedIteration.run (subdivisionStep d M f eta δ) k p from
      funext (subdivisionEndpoint_eq_run d M k f eta δ p)]
  exact
    FiniteSeedIteration.map_run_eq_pow (subdivisionStep d M f eta δ)
      (measurable_subdivisionStep d M f eta δ hf hδ) (seedLaw d M)
      (subdivisionStepKernel d M f eta δ)
      (subdivisionStepKernel_apply_seed d M f eta δ hf hδ) k p

/-- Integrating keeps the original probability label and every dependency within it. -/
theorem subdivisionEndpoint_retained_law (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (μ : Measure L) [IsProbabilityMeasure μ]
    (a0 : L → ℝ) (x0 : L → E d) (ha0 : Measurable a0) (hx0 : Measurable x0)
    (k : ℕ) :
    (μ.prod (subdivisionSeedLaw d M k)).map
        (fun z => subdivisionEndpoint d M k f eta δ
          (subdivisionInitialState d a0 x0 z.1) z.2) =
      μ.bind (fun label => subdivisionKernel d M f eta δ k
        (subdivisionInitialState d a0 x0 label)) := by
  have hi : Measurable (subdivisionInitialState d a0 x0) :=
    (measurable_id.prodMk ha0).prodMk hx0
  have hm : Measurable (fun z : L × (Fin k → Seed d M) =>
      subdivisionEndpoint d M k f eta δ (subdivisionInitialState d a0 x0 z.1) z.2) :=
    (measurable_subdivisionEndpoint d M k f eta δ hf hδ).comp
    ((hi.comp measurable_fst).prodMk measurable_snd)
  let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw
    infer_instance
  rw [SqrtDiffusion.Algorithm.Execution.dispatch_prod_map _ _ _ hm]
  congr 1
  funext label
  exact subdivisionEndpoint_law d M f eta δ hf hδ k (subdivisionInitialState d a0 x0 label)

open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-- The same identity for the actual typed oracle execution, projected to endpoint. -/
theorem executeSubdivisionOracle_endpoint_law (d M : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1)) (hδ : Measurable δ)
    (k : ℕ) (p : SubdivisionState d L) :
    (subdivisionSeedLaw d M k).map (fun q =>
      ((p.1.1, p.1.2 + (k : ℝ) * δ p.1.1),
        (run score (executeSubdivisionOracle d M k (drift p.1.1)
          eta (δ p.1.1) p.1.2 p.2 q)).1.1)) =
      subdivisionKernel d M (fun label u y => (run score (drift label u y)).1)
        eta δ k p := by
  rw [← subdivisionEndpoint_law d M
    (fun label u y => (run score (drift label u y)).1) eta δ hf hδ k p]
  congr 1
  funext q
  rw [run_executeSubdivisionOracle]
  rfl

/-- Original labels and absolute clocks are retained for the actual CorrectorV3 run. -/
theorem correctorSubdivisionOracle_retained_endpoint_law (d M : ℕ) {J : ℕ}
    (hJ : 2 ≤ J) (s h eta R : ℝ) (z mean : L → E d)
    (stored : L → CorrectorStored J (Fin d)) (score : ℝ → E d → E d)
    (hz : Measurable z) (hmean : Measurable mean) (hstored : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) (δ : L → ℝ) (hδ : Measurable δ)
    (μ : Measure L) [IsProbabilityMeasure μ] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (k : ℕ) :
    (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, a0 v.1 + (k : ℝ) * δ v.1),
        (run score (correctorSubdivisionOracle d M k hJ s h eta R
          (z v.1) (mean v.1) (stored v.1) (δ v.1) (a0 v.1) (x0 v.1) v.2)).1.1)) =
      μ.bind (fun label => subdivisionKernel d M
        (CorrectorV3.stateDrift hJ s h eta R z mean stored score) eta δ k
        (subdivisionInitialState d a0 x0 label)) := by
  rw [← subdivisionEndpoint_retained_law d M
      (CorrectorV3.stateDrift hJ s h eta R z mean stored score) eta δ
      (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score
        hz hmean hstored hscore) hδ μ a0 x0 ha0 hx0 k]
  congr 1
  funext v
  rw [run_correctorSubdivisionOracle]
  rfl

end SqrtDiffusion.Simulation.OneCoin
