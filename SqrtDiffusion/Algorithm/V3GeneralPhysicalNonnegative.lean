import SqrtDiffusion.Algorithm.V3GeneralPhysicalMain
import SqrtDiffusion.Simulation.PhysicalTimeProgramEdges

/-! The physical bounded-drift contract on every nonnegative horizon. At zero
the original tilted target and every executable seed have the initial endpoint. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Simulation.PhysicalTime
variable {d : ℕ} {H : Type*} [MeasurableSpace H]

/-- The original whole-window physical target at zero retains its label and
initial endpoint. This is the actual tilt, not a separately defined zero law. -/
theorem physicalTarget_zero_labeled_endpoint_law
    (eta alpha beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 0 → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock alpha 0) beta (reducedDrift alpha 0 gamma f)
      (bdClock_nonneg halpha le_rfl) hbeta (measurable_reducedDrift alpha 0 gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
      (fun v => (v.1, PhysicalBlock.bdPhysState halpha le_rfl le_rfl gamma eta v 0)) =
        mu.map (fun l => (l, gamma l 0)) := by
  have he := physicalTarget_initial_state_law eta alpha 0 beta gamma f heta halpha le_rfl
    hbeta hg hfm hfb mu
  have hp : Measurable (fun v : H × Diffusion.Brownian.VectorPath 0 (bdClock alpha 0) (Fin d) =>
      ((v.1, (0:ℝ)), PhysicalBlock.bdPhysState halpha le_rfl le_rfl gamma eta v 0)) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (PhysicalBlock.measurable_bdPhysState halpha le_rfl le_rfl hg eta 0)
  have hi : Measurable (subdivisionInitialState d (fun _ : H => 0) (fun l => gamma l 0)) :=
    (measurable_id.prodMk measurable_const).prodMk
      (hg.comp (measurable_id.prodMk measurable_const))
  have hproject : Measurable (fun v : (H × ℝ) × E d => (v.1.1, v.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hx := congrArg (fun nu => nu.map (fun v : (H × ℝ) × E d => (v.1.1,v.2))) he
  rw [Measure.map_map hproject hp, Measure.map_map hproject hi] at hx
  exact hx

/-- Every zero-horizon seed realizes the same labeled initial law. -/
theorem physicalProgram_zero_labeled_endpoint_law
    (eta alpha : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (m k : ℕ)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (mu.prod (subdivisionSeedLaw d m k)).map (fun v => (v.1,
      (run score (equalBlocksProgram d m k (drift v.1) eta alpha 0
        (gamma v.1) (gamma v.1 0) v.2)).1.1)) = mu.map (fun l => (l, gamma l 0)) := by
  let : IsProbabilityMeasure (subdivisionSeedLaw d m k) := by
    unfold subdivisionSeedLaw
    infer_instance
  simp_rw [run_equalBlocks_zero_horizon_endpoint]
  have hi : Measurable (fun l : H => (l, gamma l 0)) :=
    measurable_id.prodMk (hg.comp (measurable_id.prodMk measurable_const))
  rw [show (fun v : H × (Fin k → OneCoin.Seed d m) => (v.1, gamma v.1 0)) =
      (fun l : H => (l,gamma l 0)) ∘ Prod.fst from rfl,
    ← Measure.map_map hi measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- A zero-time prescribed moment order remains nonnegative, as required by
its unchanged polynomial evaluation-count formula. -/
theorem physMomentOrder_zero_nonneg (C beta eta epsilon : ℝ)
    (heta : 0 < eta) (hC : 512 ≤ C) (hepsilon : 0 < epsilon) (hepsilonhi : epsilon < 1/4) :
    0 ≤ physMomentOrder C beta eta 0 epsilon := by
  rw [physMomentOrder_literal C beta eta 0 epsilon heta.ne']
  simp only [mul_zero, zero_div, add_zero, mul_one]
  have hratio : 1 ≤ C / epsilon := (le_div_iff₀ hepsilon).mpr (by linarith)
  exact mul_nonneg (by linarith) (by linarith [Real.log_nonneg hratio])

/-- The unlabelled original target is the corresponding projection of its
labeled zero-time law. -/
theorem physicalTarget_zero_endpoint_law
    (eta alpha beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 0 → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock alpha 0) beta (reducedDrift alpha 0 gamma f)
      (bdClock_nonneg halpha le_rfl) hbeta (measurable_reducedDrift alpha 0 gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
      (fun v => PhysicalBlock.bdPhysState halpha le_rfl le_rfl gamma eta v 0) =
        mu.map (fun l => gamma l 0) := by
  have he := congrArg (fun nu : Measure (H × E d) => nu.map Prod.snd)
    (physicalTarget_zero_labeled_endpoint_law eta alpha beta gamma f heta halpha hbeta
      hg hfm hfb mu)
  have hi : Measurable (fun l : H => (l, gamma l 0)) :=
    measurable_id.prodMk (hg.comp (measurable_id.prodMk measurable_const))
  rw [Measure.map_map measurable_snd
    (measurable_fst.prodMk (PhysicalBlock.measurable_bdPhysState halpha le_rfl le_rfl hg eta 0)),
    Measure.map_map measurable_snd hi] at he
  exact he

/-- The every-seed zero-time endpoint identity also holds after removing labels. -/
theorem physicalProgram_zero_endpoint_law
    (eta alpha : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (m k : ℕ)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (mu.prod (subdivisionSeedLaw d m k)).map (fun v =>
      (run score (equalBlocksProgram d m k (drift v.1) eta alpha 0
        (gamma v.1) (gamma v.1 0) v.2)).1.1) = mu.map (fun l => gamma l 0) := by
  let : IsProbabilityMeasure (subdivisionSeedLaw d m k) := by
    unfold subdivisionSeedLaw
    infer_instance
  simp_rw [run_equalBlocks_zero_horizon_endpoint]
  have hi : Measurable (fun l : H => gamma l 0) :=
    hg.comp (measurable_id.prodMk measurable_const)
  rw [show (fun v : H × (Fin k → OneCoin.Seed d m) => gamma v.1 0) =
      (fun l : H => gamma l 0) ∘ Prod.fst from rfl,
    ← Measure.map_map hi measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

variable [StandardBorelSpace H] [Nonempty H]

/-- The full physical bounded-drift contract also includes the zero horizon. -/
theorem bounded_drift_physical_nonnegative
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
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
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
    let P := Q.map (fun v => PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h)
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v => (run score (physPrescribedProgram d (drift v.1) eta alpha (gamma v.1)
        C beta h p (gamma v.1 0) v.2)).1.1)
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤ ε ^ 2 ∧
      totalVariationDistance P S ≤ ε ∧
      ∀ l (q : PhysPrescribedSeeds d C beta eta h p)
        (out : PhysicalTime.SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta h p (gamma l 0) q) out trace →
        (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (beta ^ 2 * h / eta) * p ^ 2 := by
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have hzero' : h = 0 := hzero.symm
    subst h
    intro p k m f Q P S
    have hPzero : P = mu.map (fun l => gamma l 0) :=
      physicalTarget_zero_endpoint_law eta alpha beta gamma f heta halpha hbeta hg hfm hfb mu
    have hSzero : S = mu.map (fun l => gamma l 0) :=
      physicalProgram_zero_endpoint_law eta alpha gamma drift score m k hg mu
    have hsame : P = S := hPzero.trans hSzero.symm
    have hS : IsProbabilityMeasure S := by
      rw [hSzero]
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable (fun l : H => gamma l 0) from
          hg.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure S := hS
    have he : (fun y => ((S.rnDeriv S y).toReal)^2) =ᵐ[S] (fun _ => (1:ℝ)) := by
      filter_upwards [S.rnDeriv_self] with y hy
      simp only [hy, ENNReal.toReal_one, one_pow]
    have hi : Integrable (fun y => ((S.rnDeriv S y).toReal)^2) S :=
      (integrable_const 1).congr he.symm
    have hint : (∫ y, ((S.rnDeriv S y).toReal)^2 ∂S) = 1 := by
      rw [integral_congr_ae he]
      simp
    rw [hsame]
    refine ⟨hS, hS, Measure.AbsolutelyContinuous.rfl, hi, ?_, ?_, ?_⟩
    · rw [hint, Real.log_one]
      exact sq_nonneg ε
    · rw [totalVariationDistance_self]
      exact hε.le
    · intro l q out trace hr
      have hc : ExactCalls 0 (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta 0 p (gamma l 0) q) :=
        equalBlocksProgram_zero_horizon_exactCalls d m k (drift l) eta alpha
          (gamma l) (gamma l 0) q
      rw [hc.replies_length hr]
      have hp0 : 0 ≤ p := physMomentOrder_zero_nonneg C beta eta ε heta hC hε hεhi
      have hC0 : 0 ≤ C := by linarith
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
      positivity
  · exact bounded_drift_physical eta alpha h beta gamma drift score heta halpha hpos hbeta
      hg hfm hfb hcall mu C ε hC hε hεhi


/-- The full physical bounded-drift contract also includes the zero horizon. -/
theorem bounded_drift_physical_labeled_nonnegative
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d)
    (drift : H → ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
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
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu
    let P := Q.map (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h))
    let S := (mu.prod (subdivisionSeedLaw d m k)).map (fun v => (v.1, (run score (physPrescribedProgram d (drift v.1) eta alpha (gamma v.1)
        C beta h p (gamma v.1 0) v.2)).1.1))
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal) ^ 2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal) ^ 2 ∂S) ≤ ε ^ 2 ∧
      totalVariationDistance P S ≤ ε ∧
      ∀ l (q : PhysPrescribedSeeds d C beta eta h p)
        (out : PhysicalTime.SubdivisionResult d) (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta h p (gamma l 0) q) out trace →
        (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (beta ^ 2 * h / eta) * p ^ 2 := by
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have hzero' : h = 0 := hzero.symm
    subst h
    intro p k m f Q P S
    have hPzero : P = mu.map (fun l => (l,gamma l 0)) :=
      physicalTarget_zero_labeled_endpoint_law eta alpha beta gamma f heta halpha hbeta hg hfm hfb mu
    have hSzero : S = mu.map (fun l => (l,gamma l 0)) :=
      physicalProgram_zero_labeled_endpoint_law eta alpha gamma drift score m k hg mu
    have hsame : P = S := hPzero.trans hSzero.symm
    have hS : IsProbabilityMeasure S := by
      rw [hSzero]
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable (fun l : H => (l,gamma l 0)) from
          measurable_id.prodMk (hg.comp (measurable_id.prodMk measurable_const))).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure S := hS
    have he : (fun y => ((S.rnDeriv S y).toReal)^2) =ᵐ[S] (fun _ => (1:ℝ)) := by
      filter_upwards [S.rnDeriv_self] with y hy
      simp only [hy, ENNReal.toReal_one, one_pow]
    have hi : Integrable (fun y => ((S.rnDeriv S y).toReal)^2) S :=
      (integrable_const 1).congr he.symm
    have hint : (∫ y, ((S.rnDeriv S y).toReal)^2 ∂S) = 1 := by
      rw [integral_congr_ae he]
      simp
    rw [hsame]
    refine ⟨hS, hS, Measure.AbsolutelyContinuous.rfl, hi, ?_, ?_, ?_⟩
    · rw [hint, Real.log_one]
      exact sq_nonneg ε
    · rw [totalVariationDistance_self]
      exact hε.le
    · intro l q out trace hr
      have hc : ExactCalls 0 (physPrescribedProgram d (drift l) eta alpha (gamma l)
          C beta 0 p (gamma l 0) q) :=
        equalBlocksProgram_zero_horizon_exactCalls d m k (drift l) eta alpha
          (gamma l) (gamma l 0) q
      rw [hc.replies_length hr]
      have hp0 : 0 ≤ p := physMomentOrder_zero_nonneg C beta eta ε heta hC hε hεhi
      have hC0 : 0 ≤ C := by linarith
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
      positivity
  · exact bounded_drift_physical_labeled eta alpha h beta gamma drift score heta halpha hpos hbeta
      hg hfm hfb hcall mu C ε hC hε hεhi

end SqrtDiffusion.Algorithm.V3General
