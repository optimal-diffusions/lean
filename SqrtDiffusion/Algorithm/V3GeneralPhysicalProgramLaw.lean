import SqrtDiffusion.Algorithm.V3GeneralPhysicalCoarsening
import SqrtDiffusion.Algorithm.V3GeneralBoundedDrift
import SqrtDiffusion.Simulation.PhysicalBlock.ProgramLaw

/-! Initialization and terminal projection for the literal physical subdivision.
Reconstructed after the 2026-10-18 executor reset; pending a fresh strict build.
The field is the evaluated supplied program, and the target is the original
whole-window tilt. There is no assumed accuracy or program-law premise. -/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.FiniteHistoryTerminal

variable {d : ℕ} {H : Type*} [MeasurableSpace H]

/-- The original tilted path starts at the original label's guide value. -/
theorem physicalTarget_initial_state_law
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
      (fun v => ((v.1, (0:ℝ)), PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v 0)) =
    mu.map (subdivisionInitialState d (fun _ => 0) (fun l => gamma l 0)) := by
  let D := reducedDrift alpha h gamma f
  let hDm := measurable_reducedDrift alpha h gamma f hg hfm
  let hDb := norm_reducedDrift_le halpha hbeta gamma f hfb
  let Q := genTilt eta (bdClock alpha h) beta D (bdClock_nonneg halpha hh) hbeta hDm hDb mu
  have hz := brownianBaseline_initial_ae eta (bdClock alpha h) beta D
    (bdClock_nonneg halpha hh) hbeta hDm hDb mu
  have hn : PhysicalBlock.bdPhysNode halpha hh (le_rfl : bdClock alpha h ≤ bdClock alpha h) 0 =
      ⟨0, le_rfl, bdClock_nonneg halpha hh⟩ := by
    apply Subtype.ext
    simp [PhysicalBlock.bdPhysNode, bdClock_at_zero]
  have he : (fun v : H × VectorPath 0 (bdClock alpha h) (Fin d) =>
      ((v.1, (0:ℝ)), PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v 0)) =ᵐ[Q]
      (fun v => subdivisionInitialState d (fun _ => 0) (fun l => gamma l 0) v.1) := by
    filter_upwards [hz] with v hv
    change Real.sqrt (2*eta) • v.2 ⟨0,le_rfl,bdClock_nonneg halpha hh⟩ = 0 at hv
    simp only [PhysicalBlock.bdPhysState, hn, hv, smul_zero, add_zero, subdivisionInitialState]
  change Q.map _ = _
  rw [Measure.map_congr he]
  have hi : Measurable (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun l => gamma l 0)) :=
    (measurable_id.prodMk measurable_const).prodMk
      (hg.comp (measurable_id.prodMk measurable_const))
  rw [show (fun v : H × VectorPath 0 (bdClock alpha h) (Fin d) =>
      subdivisionInitialState d (fun _ => 0) (fun l => gamma l 0) v.1) =
      subdivisionInitialState d (fun _ => 0) (fun l => gamma l 0) ∘ Prod.fst from rfl,
    ← Measure.map_map hi measurable_fst,
    genTilt_label_law eta (bdClock alpha h) beta D heta (bdClock_nonneg halpha hh)
      hbeta hDm hDb mu]

/-- The finite history uses exactly the original executable initialization. -/
theorem physicalGrid_initial_history_law
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] (k : ℕ) :
    (genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
        (SqrtDiffusion.observedHistory (fun i v => ((v.1, equalStepTime h k i),
          PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v (equalStepTime h k i))) 0) =
      (mu.map (subdivisionInitialState d (fun _ => 0) (fun l => gamma l 0))).map initialHistory := by
  rw [SqrtDiffusion.map_observedHistory_zero _ _
    ((measurable_fst.prodMk measurable_const).prodMk
      (PhysicalBlock.measurable_bdPhysState halpha hh le_rfl hg eta (equalStepTime h k 0)))]
  have hi := physicalTarget_initial_state_law eta alpha h beta gamma f heta halpha hh hbeta
    hg hfm hfb mu
  have h0 : equalStepTime h k 0 = (0 : ℝ) := by
    simp only [equalStepTime, Nat.cast_zero, zero_mul]
  rw [h0]
  exact congrArg (Measure.map initialHistory) hi

variable [StandardBorelSpace H] [Nonempty H]

/-- The proved physical-history estimate for the actual typed equal-block program. -/
theorem physicalGridProgram_endpoint_renyi_bound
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
    let P := Q.map (fun v => PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h)
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v =>
      (run score (PhysicalTime.equalBlocksProgram d m k (drift v.1)
          eta alpha h (gamma v.1) (gamma v.1 0) v.2)).1.1)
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
  let phi : History (SubdivisionState d H) k → E d := Prod.snd ∘ last k
  have hphi : Measurable phi := measurable_snd.comp (measurable_last k)
  have hm := renyi_map_le P S hb.1 phi hphi hb.2.1
  have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have htime : equalStepTime h k k = h := by
    unfold equalStepTime
    field_simp
  have ht : P.map phi = Q.map (fun v => PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h) := by
    rw [show P.map phi = Q.map (phi ∘ SqrtDiffusion.observedHistory Y k) from
      Measure.map_map hphi hhistory]
    congr 1
    funext v
    simp only [phi, last, SqrtDiffusion.observedHistory, Function.comp_def, Y, htime]
  have hs : S.map phi = (mu.prod (subdivisionSeedLaw d m k)).map (fun v =>
      (run score (PhysicalTime.equalBlocksProgram d m k (drift v.1)
          eta alpha h (gamma v.1) (gamma v.1 0) v.2)).1.1) :=
    PhysicalBlock.equalBlocksProgram_finiteHistory_endpoint_law d m k drift score eta alpha h gamma
      hfm hg mu (fun l => gamma l 0) hx
  rw [ht, hs] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.trans hb.2.2⟩

end SqrtDiffusion.Algorithm.V3General
