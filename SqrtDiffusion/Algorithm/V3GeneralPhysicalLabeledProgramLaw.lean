import SqrtDiffusion.Algorithm.V3GeneralPhysicalProgramLaw

/-! Retain the original label in the final physical program-law projection.
Reconstructed after the 2026-10-18 executor reset; pending a fresh strict build. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.FiniteHistoryTerminal

namespace SqrtDiffusion.Simulation.PhysicalBlock
open OneCoin (E Seed SubdivisionState subdivisionSeedLaw)
open SqrtDiffusion.Algorithm.Execution ScoreProgram

variable {L : Type*} [MeasurableSpace L]

/-- Drop only the deterministic clock, keeping the complete original label. -/
def physLabeledEndpoint (d : ℕ) (p : SubdivisionState d L) : L × E d := (p.1.1, p.2)

theorem measurable_physLabeledEndpoint (d : ℕ) :
    Measurable (physLabeledEndpoint (L := L) d) := measurable_fst.fst.prodMk measurable_snd

theorem measurable_equalBlocksProgram_labeled_endpoint (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (x0 : L → E d) (hx0 : Measurable x0) :
    Measurable (fun v : L × (Fin k → Seed d M) =>
      (v.1, (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
        eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1)) :=
  measurable_fst.prodMk
    (measurable_equalBlocksProgram_endpoint d M k drift score eta alpha h gamma hf hg x0 hx0)

/-- The terminal-history identity keeps the same label as the literal program. -/
theorem equalBlocksProgram_finiteHistory_labeled_endpoint_law (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (x0 : L → E d) (hx0 : Measurable x0) :
    (physSubdivisionHistoryLaw d M (fun l u x => (run score (drift l u x)).1)
      eta alpha (h/(k:ℝ)) gamma mu (fun _ => 0) x0 k).map
        (physLabeledEndpoint d ∘ last k) =
      (mu.prod (subdivisionSeedLaw d M k)).map (fun v =>
        (v.1, (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
          eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1)) := by
  have ht := executeSubdivisionOracle_finiteHistory_terminal_law d M drift score
    eta alpha (h/(k:ℝ)) gamma hf hg mu (fun _ => 0) x0 measurable_const hx0 k
  have hm : Measurable (fun v : L × (Fin k → Seed d M) =>
      ((v.1, (0:ℝ)+(k:ℝ)*(h/(k:ℝ))),
        (run score (PhysicalTime.executeSubdivisionOracle d M k (drift v.1)
          eta alpha (h/(k:ℝ)) (gamma v.1) 0 (x0 v.1) v.2)).1.1)) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalBlocksProgram_endpoint d M k drift score eta alpha h gamma hf hg x0 hx0)
  rw [← Measure.map_map (measurable_physLabeledEndpoint d) (measurable_last k), ht,
    Measure.map_map (measurable_physLabeledEndpoint d) hm]
  rfl

theorem equalBlocksProgram_labeled_endpoint_isProbability (d M k : ℕ)
    (drift : L → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : L → ℝ → E d)
    (hf : Measurable (fun p : (L × ℝ) × E d =>
      (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (mu : Measure L) [IsProbabilityMeasure mu] (x0 : L → E d) (hx0 : Measurable x0) :
    IsProbabilityMeasure ((mu.prod (subdivisionSeedLaw d M k)).map (fun v =>
      (v.1, (run score (PhysicalTime.equalBlocksProgram d M k (drift v.1)
        eta alpha h (gamma v.1) (x0 v.1) v.2)).1.1))) := by
  let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_equalBlocksProgram_labeled_endpoint d M k drift score eta alpha h gamma hf hg x0 hx0).aemeasurable).mpr
      inferInstance

end SqrtDiffusion.Simulation.PhysicalBlock

namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]

/-- The proved physical-history estimate for the actual typed equal-block program. -/
theorem physicalGridProgram_labeled_endpoint_renyi_bound
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d =>
      (run score (drift q.1.1 q.1.2 q.2)).1))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖(run score (drift l u x)).1‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (hhpos : 0 < h) (k : ℕ) (hk : 0 < k)
    (p : ℝ) (hp : 2 ≤ p) (hbudget : beta^2*(h/(k:ℝ))/eta*p ≤ 1/50)
    (hsmall : 2*beta^2*(h/(k:ℝ))/eta ≤ 1/128) (m : ℕ) :
    let f := fun l u x => (run score (drift l u x)).1
    let Q := genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
    let P := Q.map (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h))
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v =>
      (v.1, (run score (PhysicalTime.equalBlocksProgram d m k (drift v.1)
          eta alpha h (gamma v.1) (gamma v.1 0) v.2)).1.1))
    P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
        k*(8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2)) := by
  let f := fun l u x => (run score (drift l u x)).1
  let Q := genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
    (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
    (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
  let Y := fun (i : ℕ) (v : H × VectorPath 0 (bdClock alpha h) (Fin d)) =>
    ((v.1, equalStepTime h k i),
      PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v (equalStepTime h k i))
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (measurable_fst.prodMk measurable_const).prodMk
      (PhysicalBlock.measurable_bdPhysState halpha hh le_rfl hg eta (equalStepTime h k i))
  let P := Q.map (SqrtDiffusion.observedHistory Y k)
  let K := PhysicalBlock.physBlockStepKernel d m f eta alpha (h/(k:ℝ)) gamma
  let S := PhysicalBlock.physSubdivisionHistoryLaw d m f eta alpha (h/(k:ℝ)) gamma mu
    (fun _ => 0) (fun l => gamma l 0) k
  let : IsProbabilityMeasure Q := isProbabilityMeasure_genTilt eta (bdClock alpha h) beta
    (reducedDrift alpha h gamma f) (bdClock_nonneg halpha hh) hbeta
    (measurable_reducedDrift alpha h gamma f hg hfm)
    (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
  have hhistory : Measurable (SqrtDiffusion.observedHistory Y k) :=
    Measurable.of_eval fun i => hY i.val
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hhistory.aemeasurable).mpr inferInstance
  have hx : Measurable (fun l => gamma l 0) := hg.comp (measurable_id.prodMk measurable_const)
  have hi : Measurable (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun l => gamma l 0)) :=
    (measurable_id.prodMk measurable_const).prodMk hx
  let : IsProbabilityMeasure (mu.map
      (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun l => gamma l 0))) :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((mu.map
      (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun l => gamma l 0))).map initialHistory) :=
    (Measure.isProbabilityMeasure_map_iff measurable_initialHistory.aemeasurable).mpr inferInstance
  let : IsMarkovKernel K := PhysicalBlock.physBlockStepKernel_isMarkov
    d m f eta alpha (h/(k:ℝ)) gamma hfm hg
  let : IsProbabilityMeasure S := by
    unfold S PhysicalBlock.physSubdivisionHistoryLaw
    infer_instance
  have hb := physicalGridHistory_renyi_bound eta alpha h beta gamma f heta halpha hh hbeta
    hg hfm hfb mu hhpos k p hp hbudget hsmall m
  dsimp only at hb
  rw [physicalGrid_initial_history_law eta alpha h beta gamma f heta halpha hh hbeta
    hg hfm hfb mu k] at hb
  change P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
    Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
      k*(8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2)) at hb
  let phi : History (SubdivisionState d H) k → H × E d := PhysicalBlock.physLabeledEndpoint d ∘ last k
  have hphi : Measurable phi := (PhysicalBlock.measurable_physLabeledEndpoint d).comp (measurable_last k)
  have hm := renyi_map_le P S hb.1 phi hphi hb.2.1
  have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have htime : equalStepTime h k k = h := by
    unfold equalStepTime
    field_simp
  have ht : P.map phi = Q.map (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h)) := by
    rw [show P.map phi = Q.map (phi ∘ SqrtDiffusion.observedHistory Y k) from
      Measure.map_map hphi hhistory]
    congr 1
    funext v
    simp only [phi, PhysicalBlock.physLabeledEndpoint, last, SqrtDiffusion.observedHistory, Function.comp_def, Y, htime]
  have hs : S.map phi = (mu.prod (subdivisionSeedLaw d m k)).map (fun v =>
      (v.1, (run score (PhysicalTime.equalBlocksProgram d m k (drift v.1)
          eta alpha h (gamma v.1) (gamma v.1 0) v.2)).1.1)) :=
    PhysicalBlock.equalBlocksProgram_finiteHistory_labeled_endpoint_law d m k drift score eta alpha h gamma
      hfm hg mu (fun l => gamma l 0) hx
  rw [ht, hs] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.trans hb.2.2⟩

end SqrtDiffusion.Algorithm.V3General
