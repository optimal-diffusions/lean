import SqrtDiffusion.Algorithm.V3GeneralPhysicalProgramLaw
import SqrtDiffusion.Algorithm.V3GeneralPhysicalLabeledProgramLaw
import SqrtDiffusion.Algorithm.V3GeneralPhysicalTargetLaw
import SqrtDiffusion.Algorithm.V3PhysicalBoundedBudget

/-! # The physical-horizon bounded-drift theorem

The parameters depend on beta² h / eta and do not depend on damping. The
endpoint law is the original whole-window Girsanov target, and the sampling
law is the literal equal-physical-block program. Labels may be retained.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin (E subdivisionSeedLaw)
open SqrtDiffusion.Simulation.PhysicalTime

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]

/-- Physical endpoint accuracy and raw-reply evaluation bound. -/
theorem bounded_drift_physical
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 < h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d =>
      (run score (drift q.1.1 q.1.2 q.2)).1))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖(run score (drift l u x)).1‖ ≤ beta)
    (hcall : ∀ l u, u ∈ Icc 0 h → ∀ x, ExactCalls 1 (drift l u x))
    (mu : Measure H) [IsProbabilityMeasure mu]
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1 / 4) :
    let p := physMomentOrder C beta eta h ε
    let k := physBlockCount C beta eta h p
    let m := physDepth C p
    let f := fun l u x => (run score (drift l u x)).1
    let Q := genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh.le) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
    let P := Q.map (fun v => PhysicalBlock.bdPhysState halpha hh.le le_rfl gamma eta v h)
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v => (run score (physPrescribedProgram d (drift v.1) eta alpha (gamma v.1)
        C beta h p (gamma v.1 0) v.2)).1.1)
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤ ε ^ 2 ∧
      totalVariationDistance P S ≤ ε ∧
      ∀ l (q : PhysPrescribedSeeds d C beta eta h p)
        (out : SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta h p (gamma l 0) q) out trace →
        (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (beta ^ 2 * h / eta) * p ^ 2 := by
  intro p k m f Q P S
  have hC128 : 128 ≤ C := by linarith
  have hp : 2 ≤ p := physMomentOrder_ge_two C beta eta h ε hC128 heta hh hε hεhi
  have hk : 0 < k := physBlockCount_pos C beta eta h p
  have hgates := phys_local_gates C beta eta h p hC128 heta hh hp
  have hscale : (beta / eta) ^ 2 * (eta * (h / (k : ℝ))) * 2 =
      2 * beta ^ 2 * (h / (k : ℝ)) / eta := by
    field_simp [heta.ne', ne_of_gt (Nat.cast_pos.mpr hk)]
  have hsmall : 2 * beta ^ 2 * (h / (k : ℝ)) / eta ≤ 1 / 128 := by
    rw [← hscale]
    exact hgates.2.2
  have hb := physicalGridProgram_endpoint_renyi_bound eta alpha h beta gamma drift score
    heta halpha hh.le hbeta hg hfm hfb mu hh k hk p hp hgates.2.1 hsmall m
  change P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
    Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤
      (k : ℝ) * (8 * (1 / 4 : ℝ) ^ m + 8 * (2 : ℝ) ^ (-p - 2)) at hb
  have hpow : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
    rw [pow_two, ← mul_pow]
    norm_num
  have herr : (k : ℝ) * (8 * (1 / 4 : ℝ) ^ m + 8 * (2 : ℝ) ^ (-p - 2)) ≤ ε ^ 2 := by
    rw [← hpow]
    exact phys_accumulated_error C beta eta h ε hC heta hh hε hεhi
  have hlog := hb.2.2.trans herr
  let : IsProbabilityMeasure Q := isProbabilityMeasure_genTilt eta (bdClock alpha h) beta
    (reducedDrift alpha h gamma f) (bdClock_nonneg halpha hh.le) hbeta
    (measurable_reducedDrift alpha h gamma f hg hfm)
    (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
  let hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (PhysicalBlock.measurable_bdPhysState halpha hh.le le_rfl hg eta h).aemeasurable).mpr inferInstance
  let hS : IsProbabilityMeasure S := PhysicalBlock.equalBlocksProgram_endpoint_isProbability
    d m k drift score eta alpha h gamma hfm hg mu (fun l => gamma l 0)
    (hg.comp (measurable_id.prodMk measurable_const))
  refine ⟨hP, hS, hb.1, hb.2.1, hlog,
    OneCoin.totalVariation_le_of_renyi_sq P S hb.1 ε hε hεhi hb.2.1 hlog, ?_⟩
  intro l q out trace hr
  exact source_physPrescribed_replies_bound d (drift l) eta alpha (gamma l)
    C beta h ε (gamma l 0) q hC heta hh hε hεhi (hcall l) hr

/-- Physical endpoint accuracy and raw-reply evaluation bound, retaining the label. -/
theorem bounded_drift_physical_labeled
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 < h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d =>
      (run score (drift q.1.1 q.1.2 q.2)).1))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖(run score (drift l u x)).1‖ ≤ beta)
    (hcall : ∀ l u, u ∈ Icc 0 h → ∀ x, ExactCalls 1 (drift l u x))
    (mu : Measure H) [IsProbabilityMeasure mu]
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1 / 4) :
    let p := physMomentOrder C beta eta h ε
    let k := physBlockCount C beta eta h p
    let m := physDepth C p
    let f := fun l u x => (run score (drift l u x)).1
    let Q := genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh.le) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
    let P := Q.map (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh.le le_rfl gamma eta v h))
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v => (v.1, (run score (physPrescribedProgram d (drift v.1) eta alpha (gamma v.1)
        C beta h p (gamma v.1 0) v.2)).1.1))
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤ ε ^ 2 ∧
      totalVariationDistance P S ≤ ε ∧
      ∀ l (q : PhysPrescribedSeeds d C beta eta h p)
        (out : SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta h p (gamma l 0) q) out trace →
        (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (beta ^ 2 * h / eta) * p ^ 2 := by
  intro p k m f Q P S
  have hC128 : 128 ≤ C := by linarith
  have hp : 2 ≤ p := physMomentOrder_ge_two C beta eta h ε hC128 heta hh hε hεhi
  have hk : 0 < k := physBlockCount_pos C beta eta h p
  have hgates := phys_local_gates C beta eta h p hC128 heta hh hp
  have hscale : (beta / eta) ^ 2 * (eta * (h / (k : ℝ))) * 2 =
      2 * beta ^ 2 * (h / (k : ℝ)) / eta := by
    field_simp [heta.ne', ne_of_gt (Nat.cast_pos.mpr hk)]
  have hsmall : 2 * beta ^ 2 * (h / (k : ℝ)) / eta ≤ 1 / 128 := by
    rw [← hscale]
    exact hgates.2.2
  have hb := physicalGridProgram_labeled_endpoint_renyi_bound eta alpha h beta gamma drift score
    heta halpha hh.le hbeta hg hfm hfb mu hh k hk p hp hgates.2.1 hsmall m
  change P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
    Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤
      (k : ℝ) * (8 * (1 / 4 : ℝ) ^ m + 8 * (2 : ℝ) ^ (-p - 2)) at hb
  have hpow : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
    rw [pow_two, ← mul_pow]
    norm_num
  have herr : (k : ℝ) * (8 * (1 / 4 : ℝ) ^ m + 8 * (2 : ℝ) ^ (-p - 2)) ≤ ε ^ 2 := by
    rw [← hpow]
    exact phys_accumulated_error C beta eta h ε hC heta hh hε hεhi
  have hlog := hb.2.2.trans herr
  let : IsProbabilityMeasure Q := isProbabilityMeasure_genTilt eta (bdClock alpha h) beta
    (reducedDrift alpha h gamma f) (bdClock_nonneg halpha hh.le) hbeta
    (measurable_reducedDrift alpha h gamma f hg hfm)
    (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
  let hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (PhysicalBlock.measurable_bdPhysState halpha hh.le le_rfl hg eta h)).aemeasurable).mpr inferInstance
  let hS : IsProbabilityMeasure S := PhysicalBlock.equalBlocksProgram_labeled_endpoint_isProbability
    d m k drift score eta alpha h gamma hfm hg mu (fun l => gamma l 0)
    (hg.comp (measurable_id.prodMk measurable_const))
  refine ⟨hP, hS, hb.1, hb.2.1, hlog,
    OneCoin.totalVariation_le_of_renyi_sq P S hb.1 ε hε hεhi hb.2.1 hlog, ?_⟩
  intro l q out trace hr
  exact source_physPrescribed_replies_bound d (drift l) eta alpha (gamma l)
    C beta h ε (gamma l 0) q hC heta hh hε hεhi (hcall l) hr

end SqrtDiffusion.Algorithm.V3General
