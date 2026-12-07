import SqrtDiffusion.Simulation.PhysicalBlock.BlockComposition
import SqrtDiffusion.Simulation.FiniteSeedIteration
import SqrtDiffusion.Probability.FiniteHistoryTerminal

/-! Literal physical subdivision and its finite-history terminal law.
Reconstructed after the 2026-10-18 executor reset; pending a fresh strict build.
All seed guards, acceptance outcomes and returned fallback states are retained.
The identities assert a terminal marginal, not a full execution-record law. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.FiniteHistoryTerminal

namespace SqrtDiffusion.Simulation.PhysicalBlock
open OneCoin (E Seed seedLaw SubdivisionState subdivisionSeedLaw subdivisionInitialState
  subdivisionStateUpdate measurable_subdivisionStateUpdate)

variable {L : Type*} [MeasurableSpace L]

/-- The actual local execution, retaining the original label and physical clock. -/
def physBlockStep (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (p : SubdivisionState d L) (q : Seed d M) : SubdivisionState d L :=
  ((p.1.1, p.1.2 + delta),
    (PhysicalTime.execute d M (fun u y => f p.1.1 (p.1.2 + u) y) eta alpha delta
      (PhysicalTime.blockGuide d alpha (gamma p.1.1) p.1.2 p.2) q).2.1)

theorem measurable_physBlockStep (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) :
    Measurable (Function.uncurry (physBlockStep d M f eta alpha delta gamma)) := by
  exact (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.add_const delta)).prodMk
    (PhysicalTime.measurable_parameterizedOutput d M f eta alpha gamma
      (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
      (fun _ => delta) Prod.snd hf hg measurable_fst.fst measurable_fst.snd
      measurable_const measurable_snd)

/-- Each row is exactly the original seed pushforward of the total step. -/
theorem physBlockStepKernel_apply_seed (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) (p : SubdivisionState d L) :
    physBlockStepKernel d M f eta alpha delta gamma p =
      (seedLaw d M).map (physBlockStep d M f eta alpha delta gamma p) := by
  rw [physBlockStepKernel_apply d M f eta alpha delta gamma hf hg, PhysicalTime.outputLaw]
  have hm : Measurable (fun q : Seed d M =>
      (PhysicalTime.execute d M (fun u y => f p.1.1 (p.1.2 + u) y) eta alpha delta
        (PhysicalTime.blockGuide d alpha (gamma p.1.1) p.1.2 p.2) q).2.1) :=
    ((measurable_physBlockStep d M f eta alpha delta gamma hf hg).comp
      measurable_prodMk_left).snd
  rw [Measure.map_map measurable_prodMk_left hm]
  rfl

/-- The literal subdivision endpoint with its retained label and advanced clock. -/
def physSubdivisionEndpoint (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (p : SubdivisionState d L) (q : Fin k → Seed d M) : SubdivisionState d L :=
  ((p.1.1, p.1.2 + (k : ℝ) * delta),
    (PhysicalTime.subdivision d M (f p.1.1) eta alpha delta (gamma p.1.1)
      p.1.2 p.2 (List.ofFn q)).1)

omit [MeasurableSpace L] in
@[simp] theorem physSubdivisionEndpoint_zero (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (p : SubdivisionState d L) (q : Fin 0 → Seed d M) :
    physSubdivisionEndpoint d M 0 f eta alpha delta gamma p q = p := by
  simp [physSubdivisionEndpoint, PhysicalTime.subdivision]

omit [MeasurableSpace L] in
/-- The continuation receives the actual returned endpoint, including fallback. -/
theorem physSubdivisionEndpoint_succ (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (p : SubdivisionState d L) (q : Fin (k + 1) → Seed d M) :
    physSubdivisionEndpoint d M (k + 1) f eta alpha delta gamma p q =
      physSubdivisionEndpoint d M k f eta alpha delta gamma
        (physBlockStep d M f eta alpha delta gamma p (q 0)) (Fin.tail q) := by
  simp only [physSubdivisionEndpoint, List.ofFn_succ, PhysicalTime.subdivision, physBlockStep]
  congr 2
  push_cast
  ring

omit [MeasurableSpace L] in
theorem physSubdivisionEndpoint_eq_run (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (p : SubdivisionState d L) (q : Fin k → Seed d M) :
    physSubdivisionEndpoint d M k f eta alpha delta gamma p q =
      FiniteSeedIteration.run (physBlockStep d M f eta alpha delta gamma) k p q := by
  induction k generalizing p with
  | zero => simp only [physSubdivisionEndpoint_zero, FiniteSeedIteration.run]
  | succ k ih =>
      rw [physSubdivisionEndpoint_succ, FiniteSeedIteration.run]
      exact ih _ _

theorem measurable_physSubdivisionEndpoint (d M k : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) :
    Measurable (fun z : SubdivisionState d L × (Fin k → Seed d M) =>
      physSubdivisionEndpoint d M k f eta alpha delta gamma z.1 z.2) := by
  simpa only [physSubdivisionEndpoint_eq_run] using
    FiniteSeedIteration.measurable_run (physBlockStep d M f eta alpha delta gamma)
      (measurable_physBlockStep d M f eta alpha delta gamma hf hg) k

/-- Original independent seeds yield the power of the literal step kernel. -/
theorem physSubdivisionEndpoint_law (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) (k : ℕ)
    (p : SubdivisionState d L) :
    (subdivisionSeedLaw d M k).map (physSubdivisionEndpoint d M k f eta alpha delta gamma p) =
      (physBlockStepKernel d M f eta alpha delta gamma ^ k) p := by
  rw [show physSubdivisionEndpoint d M k f eta alpha delta gamma p =
    FiniteSeedIteration.run (physBlockStep d M f eta alpha delta gamma) k p from
      funext (physSubdivisionEndpoint_eq_run d M k f eta alpha delta gamma p)]
  exact FiniteSeedIteration.map_run_eq_pow (physBlockStep d M f eta alpha delta gamma)
    (measurable_physBlockStep d M f eta alpha delta gamma hf hg) (seedLaw d M)
    (physBlockStepKernel d M f eta alpha delta gamma)
    (physBlockStepKernel_apply_seed d M f eta alpha delta gamma hf hg) k p

theorem physSubdivisionEndpoint_retained_law (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (k : ℕ) :
    (mu.prod (subdivisionSeedLaw d M k)).map (fun z =>
      physSubdivisionEndpoint d M k f eta alpha delta gamma
        (subdivisionInitialState d a0 x0 z.1) z.2) =
      mu.bind (fun label => (physBlockStepKernel d M f eta alpha delta gamma ^ k)
        (subdivisionInitialState d a0 x0 label)) := by
  have hi : Measurable (subdivisionInitialState d a0 x0) :=
    (measurable_id.prodMk ha0).prodMk hx0
  have hm := (measurable_physSubdivisionEndpoint d M k f eta alpha delta gamma hf hg).comp
    ((hi.comp measurable_fst).prodMk measurable_snd)
  let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw
    infer_instance
  have hcomp : (fun z : L × (Fin k → Seed d M) =>
      physSubdivisionEndpoint d M k f eta alpha delta gamma
        (subdivisionInitialState d a0 x0 z.1) z.2) =
      (fun z : SubdivisionState d L × (Fin k → Seed d M) =>
          physSubdivisionEndpoint d M k f eta alpha delta gamma z.1 z.2) ∘
        (fun a : L × (Fin k → Seed d M) =>
          ((subdivisionInitialState d a0 x0 ∘ Prod.fst) a, a.2)) := rfl
  rw [hcomp, SqrtDiffusion.Algorithm.Execution.dispatch_prod_map _ _ _ hm]
  congr 1
  funext label
  exact physSubdivisionEndpoint_law d M f eta alpha delta gamma hf hg k
    (subdivisionInitialState d a0 x0 label)

/-- The repository's actual retained finite-history law. -/
def physSubdivisionHistoryLaw (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (mu : Measure L) (a0 : L → ℝ) (x0 : L → E d) (n : ℕ) :
    Measure (History (SubdivisionState d L) n) :=
  SqrtDiffusion.finiteHistoryLaw (X := fun _ => SubdivisionState d L)
    ((mu.map (subdivisionInitialState d a0 x0)).map initialHistory)
    (historyKernel (physBlockStepKernel d M f eta alpha delta gamma)) n

theorem physSubdivisionHistoryLaw_map_last (d M : ℕ) (f : L → ℝ → E d → E d)
    (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (n : ℕ) :
    (physSubdivisionHistoryLaw d M f eta alpha delta gamma mu a0 x0 n).map (last n) =
      (mu.prod (subdivisionSeedLaw d M n)).map (fun z =>
        physSubdivisionEndpoint d M n f eta alpha delta gamma
          (subdivisionInitialState d a0 x0 z.1) z.2) := by
  have hi : Measurable (subdivisionInitialState d a0 x0) :=
    (measurable_id.prodMk ha0).prodMk hx0
  let : IsProbabilityMeasure (mu.map (subdivisionInitialState d a0 x0)) :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
  let : IsMarkovKernel (physBlockStepKernel d M f eta alpha delta gamma) :=
    physBlockStepKernel_isMarkov d M f eta alpha delta gamma hf hg
  rw [physSubdivisionEndpoint_retained_law d M f eta alpha delta gamma hf hg mu a0 x0 ha0 hx0 n,
    physSubdivisionHistoryLaw, finiteHistoryLaw_map_last]
  exact SqrtDiffusion.Algorithm.Execution.dispatch_bind_map mu
    (subdivisionInitialState d a0 x0) hi (physBlockStepKernel d M f eta alpha delta gamma ^ n)
    (physBlockStepKernel d M f eta alpha delta gamma ^ n).measurable

open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-- The terminal history law of the actual typed oracle run. -/
theorem executeSubdivisionOracle_finiteHistory_terminal_law (d M : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha delta : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (a0 : L → ℝ) (x0 : L → E d)
    (ha0 : Measurable a0) (hx0 : Measurable x0) (n : ℕ) :
    (physSubdivisionHistoryLaw d M (fun l u x => (run score (drift l u x)).1)
      eta alpha delta gamma mu a0 x0 n).map (last n) =
      (mu.prod (subdivisionSeedLaw d M n)).map (fun v =>
        ((v.1, a0 v.1 + (n : ℝ) * delta),
          (run score (PhysicalTime.executeSubdivisionOracle d M n (drift v.1)
            eta alpha delta (gamma v.1) (a0 v.1) (x0 v.1) v.2)).1.1)) := by
  rw [physSubdivisionHistoryLaw_map_last d M _ eta alpha delta gamma hf hg mu a0 x0 ha0 hx0 n]
  congr 1
  funext v
  rw [PhysicalTime.run_executeSubdivisionOracle]
  rfl

/-- Endpoint measurability of the literal equal-physical-block program. -/
theorem measurable_equalBlocksProgram_endpoint (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (x0 : L → E d) (hx0 : Measurable x0) :
    Measurable (fun v : L × (Fin k → Seed d M) =>
      (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
        eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1) := by
  have hi : Measurable (subdivisionInitialState d (fun _ : L => (0 : ℝ)) x0) :=
    (measurable_id.prodMk measurable_const).prodMk hx0
  have hm := (measurable_physSubdivisionEndpoint d M k
    (fun l u x => (run score (drift l u x)).1) eta alpha (h/(k:ℝ)) gamma hf hg).comp
      ((hi.comp measurable_fst).prodMk measurable_snd)
  simpa only [Function.comp_def, physSubdivisionEndpoint, subdivisionInitialState,
    PhysicalTime.equalBlocksProgram, PhysicalTime.run_executeSubdivisionOracle] using hm.snd

/-- Only the final projection discards the label and clock. -/
theorem equalBlocksProgram_finiteHistory_endpoint_law (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (x0 : L → E d) (hx0 : Measurable x0) :
    (physSubdivisionHistoryLaw d M (fun l u x => (run score (drift l u x)).1)
      eta alpha (h/(k:ℝ)) gamma mu (fun _ => 0) x0 k).map
        (fun a => (last k a).2) =
      (mu.prod (subdivisionSeedLaw d M k)).map (fun v =>
        (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
          eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1) := by
  have ht := executeSubdivisionOracle_finiteHistory_terminal_law d M drift score
    eta alpha (h/(k:ℝ)) gamma hf hg mu (fun _ => 0) x0 measurable_const hx0 k
  have hm : Measurable (fun v : L × (Fin k → Seed d M) =>
      ((v.1, (0:ℝ)+(k:ℝ)*(h/(k:ℝ))),
        (run score (PhysicalTime.executeSubdivisionOracle d M k (drift v.1)
          eta alpha (h/(k:ℝ)) (gamma v.1) 0 (x0 v.1) v.2)).1.1)) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalBlocksProgram_endpoint d M k drift score eta alpha h gamma hf hg x0 hx0)
  change Measure.map (Prod.snd ∘ last k) _ = _
  rw [← Measure.map_map measurable_snd (measurable_last k), ht,
    Measure.map_map measurable_snd hm]
  rfl

theorem equalBlocksProgram_endpoint_isProbability (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (x0 : L → E d) (hx0 : Measurable x0) :
    IsProbabilityMeasure ((mu.prod (subdivisionSeedLaw d M k)).map (fun v =>
      (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
        eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1)) := by
  let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_equalBlocksProgram_endpoint d M k drift score eta alpha h gamma hf hg x0 hx0).aemeasurable).mpr
      inferInstance

end SqrtDiffusion.Simulation.PhysicalBlock
