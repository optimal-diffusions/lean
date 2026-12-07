import DiffusionLower.Backup.PoissonRejection
import DiffusionLower.Backup.GaussianArc
import DiffusionLower.Model.Basic
import DiffusionLower.Model.Measurability
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The actual clipped CCDR score step on a fixed private seed

Source: CCDR arXiv:2602.01338v2, Algorithm 2 and equations (13)--(15).
Statement review: `docs/lower/implementation/BACKUP-SCORE-STEP-CONTRACT.md`.
This module concerns the concrete local construction, its law and score count;
it makes no KL-accuracy or whole-sampler claim.
-/

noncomputable section
set_option maxHeartbeats 100000
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Backup

structure ScoreStepParameters where
  alpha : ℝ
  bar : ℝ
  sigmaSq : ℝ
  eta : ℝ
  clipping : ℝ
  alpha_pos : 0 < alpha
  bar_pos : 0 < bar
  sigmaSq_pos : 0 < sigmaSq
  eta_pos : 0 < eta
  clipping_pos : 0 < clipping

namespace ScoreStepParameters

def barPlus (P : ScoreStepParameters) : ℝ := P.alpha * P.bar
def sigmaPlusSq (P : ScoreStepParameters) : ℝ := P.alpha^2 * (P.sigmaSq + P.eta)
def variance (P : ScoreStepParameters) : ℝ := (P.eta⁻¹ + P.sigmaSq⁻¹)⁻¹
def physicalTime (P : ScoreStepParameters) : ℝ := P.sigmaSq / P.bar^2
def physicalTimePlus (P : ScoreStepParameters) : ℝ := P.sigmaPlusSq / P.barPlus^2
def rate (P : ScoreStepParameters) : ℝ≥0 := ⟨2*P.clipping, by positivity [P.clipping_pos]⟩

theorem barPlus_pos (P : ScoreStepParameters) : 0 < P.barPlus :=
  mul_pos P.alpha_pos P.bar_pos

theorem sigmaPlusSq_pos (P : ScoreStepParameters) : 0 < P.sigmaPlusSq :=
  mul_pos (sq_pos_of_pos P.alpha_pos) (add_pos P.sigmaSq_pos P.eta_pos)

theorem variance_pos (P : ScoreStepParameters) : 0 < P.variance :=
  inv_pos.mpr (add_pos (inv_pos.mpr P.eta_pos) (inv_pos.mpr P.sigmaSq_pos))

theorem physicalTime_pos (P : ScoreStepParameters) : 0 < P.physicalTime :=
  div_pos P.sigmaSq_pos (sq_pos_of_pos P.bar_pos)

theorem physicalTimePlus_pos (P : ScoreStepParameters) : 0 < P.physicalTimePlus :=
  div_pos P.sigmaPlusSq_pos (sq_pos_of_pos P.barPlus_pos)

end ScoreStepParameters

abbrev ScoreCachedState (d : ℕ) := Euc d × Euc d
abbrev ScoreRowSeed (d : ℕ) := Euc d × (Euc d × ℝ)
abbrev ScoreAttemptSeed (d : ℕ) := PoissonRejection.Attempt (Euc d) (ScoreRowSeed d)
abbrev ScoreCallSeed (d : ℕ) := ℕ → ScoreAttemptSeed d

variable {d : ℕ}

def cacheQuery (P : ScoreStepParameters) (xPlus : Euc d) : Query d :=
  (P.physicalTimePlus, P.barPlus⁻¹ • xPlus)

def cachedDenoiser (P : ScoreStepParameters) (s : ScoreCachedState d) : Euc d :=
  P.barPlus⁻¹ • (s.1 + P.sigmaPlusSq • (P.barPlus⁻¹ • s.2))

def scoreCenter (P : ScoreStepParameters) (s : ScoreCachedState d) : Euc d :=
  P.alpha⁻¹ • s.1 + (P.alpha*P.eta) • (P.barPlus⁻¹ • s.2)

def scoreProposal (P : ScoreStepParameters) (s : ScoreCachedState d) (g : Euc d) : Euc d :=
  scoreCenter (d := d) P s + Real.sqrt P.variance • g

def scoreArcTriple (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) : Euc d × (Euc d × Euc d) :=
  (x, (scoreCenter (d := d) P s + Real.sqrt (P.variance/2) • a.2.1,
    Real.sqrt (P.variance/2) • a.1))

def scoreArc (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) : Euc d :=
  gaussianArc a.2.2 (scoreArcTriple (d := d) P s x a)

def scoreArcVelocity (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) : Euc d :=
  gaussianArcVelocity a.2.2 (scoreArcTriple (d := d) P s x a)

def rowQuery (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) : Query d :=
  (P.physicalTime, P.bar⁻¹ • scoreArc (d := d) P s x a)

def scoreClip (B w : ℝ) : ℝ := max (-B) (min B w)

def rowWeight (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) (response : Euc d) : ℝ :=
  scoreClip P.clipping ((P.bar/P.sigmaSq) *
    ⟪scoreArcVelocity (d := d) P s x a,
      P.bar⁻¹ • (scoreArc (d := d) P s x a + P.sigmaSq • (P.bar⁻¹ • response)) -
        cachedDenoiser (d := d) P s⟫)

def oracleRowWeight (P : ScoreStepParameters) (f : Query d → Euc d)
    : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) → ℝ :=
  (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
    rowWeight (d := d) P p.1.1.1 p.1.1.2 p.1.2 p.2) ∘
  (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
    (p, f (rowQuery (d := d) P p.1.1 p.1.2 p.2)))

@[fun_prop] theorem measurable_cacheQuery (P : ScoreStepParameters) :
    Measurable (cacheQuery (d := d) P) := by unfold cacheQuery; fun_prop

@[fun_prop] theorem measurable_cachedDenoiser (P : ScoreStepParameters) :
    Measurable (cachedDenoiser (d := d) P) := by unfold cachedDenoiser; fun_prop

@[fun_prop] theorem measurable_scoreCenter (P : ScoreStepParameters) :
    Measurable (scoreCenter (d := d) P) := by unfold scoreCenter; fun_prop

@[fun_prop] theorem measurable_scoreProposal (P : ScoreStepParameters) :
    Measurable (fun p : ScoreCachedState d × Euc d => scoreProposal (d := d) P p.1 p.2) := by
  unfold scoreProposal; fun_prop

@[fun_prop] theorem measurable_scoreArcTriple (P : ScoreStepParameters) :
    Measurable (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
      scoreArcTriple (d := d) P p.1.1 p.1.2 p.2) := by
  unfold scoreArcTriple; fun_prop

@[fun_prop] theorem measurable_scoreArc (P : ScoreStepParameters) :
    Measurable (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
      scoreArc (d := d) P p.1.1 p.1.2 p.2) := by
  unfold scoreArc gaussianArc scoreArcTriple arcA arcB arcTheta
  fun_prop

@[fun_prop] theorem measurable_scoreArcVelocity (P : ScoreStepParameters) :
    Measurable (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
      scoreArcVelocity (d := d) P p.1.1 p.1.2 p.2) := by
  unfold scoreArcVelocity gaussianArcVelocity scoreArcTriple arcADot arcBDot arcTheta
  fun_prop

@[fun_prop] theorem measurable_rowQuery (P : ScoreStepParameters) :
    Measurable (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
      rowQuery (d := d) P p.1.1 p.1.2 p.2) := by
  unfold rowQuery
  apply measurable_const.prodMk
  exact (measurable_const_smul (P.bar⁻¹ : ℝ)).comp (measurable_scoreArc (d := d) P)

@[fun_prop] theorem measurable_rowWeight (P : ScoreStepParameters) :
    Measurable (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
      rowWeight (d := d) P p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have ha : Measurable (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
      scoreArc (d := d) P p.1.1.1 p.1.1.2 p.1.2) :=
    (measurable_scoreArc (d := d) P).comp measurable_fst
  have hv : Measurable (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
      scoreArcVelocity (d := d) P p.1.1.1 p.1.1.2 p.1.2) :=
    (measurable_scoreArcVelocity (d := d) P).comp measurable_fst
  have hc : Measurable (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
      cachedDenoiser (d := d) P p.1.1.1) :=
    (measurable_cachedDenoiser (d := d) P).comp measurable_fst.fst.fst
  have hd : Measurable (fun p : ((ScoreCachedState d × Euc d) × ScoreRowSeed d) × Euc d =>
      P.bar⁻¹ • (scoreArc (d := d) P p.1.1.1 p.1.1.2 p.1.2 +
        P.sigmaSq • (P.bar⁻¹ • p.2))) :=
    (measurable_const_smul (P.bar⁻¹ : ℝ)).comp
      (ha.add ((measurable_const_smul P.sigmaSq).comp
        ((measurable_const_smul (P.bar⁻¹ : ℝ)).comp measurable_snd)))
  exact measurable_const.max (measurable_const.min (measurable_const.mul (hv.inner (hd.sub hc))))

theorem rowWeight_abs_le (P : ScoreStepParameters) (s : ScoreCachedState d)
    (x : Euc d) (a : ScoreRowSeed d) (response : Euc d) :
    |rowWeight (d := d) P s x a response| ≤ P.clipping := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [P.clipping_pos]) (min_le_left _ _)

theorem measurable_oracleRowWeight (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (oracleRowWeight (d := d) P f) := by
  unfold oracleRowWeight
  have h : Measurable (fun p : (ScoreCachedState d × Euc d) × ScoreRowSeed d =>
      (p, f (rowQuery (d := d) P p.1.1 p.1.2 p.2))) :=
    measurable_id.prodMk (hf.comp (measurable_rowQuery (d := d) P))
  exact (measurable_rowWeight (d := d) P).comp h

def scoreRowLaw (d : ℕ) : Measure (ScoreRowSeed d) :=
  (stdGaussian (Euc d)).prod ((stdGaussian (Euc d)).prod PoissonRejection.unitUniform)

instance (d : ℕ) : IsProbabilityMeasure (scoreRowLaw d) := by
  unfold scoreRowLaw; infer_instance

def scoreAttemptLaw (d : ℕ) (P : ScoreStepParameters) : Measure (ScoreAttemptSeed d) :=
  PoissonRejection.attemptLaw (stdGaussian (Euc d)) (scoreRowLaw d) P.rate

instance (d : ℕ) (P : ScoreStepParameters) : IsProbabilityMeasure (scoreAttemptLaw d P) := by
  unfold scoreAttemptLaw; infer_instance

def scoreCallLaw (d : ℕ) (P : ScoreStepParameters) : Measure (ScoreCallSeed d) :=
  Measure.infinitePi (fun _ => scoreAttemptLaw d P)

instance (d : ℕ) (P : ScoreStepParameters) : IsProbabilityMeasure (scoreCallLaw d P) := by
  unfold scoreCallLaw; infer_instance

def clampCoin (c : ℝ) : ℝ := max 0 (min 1 c)

@[fun_prop] theorem measurable_clampCoin : Measurable clampCoin := by
  unfold clampCoin; fun_prop

theorem clampCoin_mem (c : ℝ) : clampCoin c ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampCoin_eq {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : clampCoin c = c := by
  simp [clampCoin, min_eq_right hc.2, max_eq_right hc.1]

theorem unitUniform_map_clampCoin :
    PoissonRejection.unitUniform.map clampCoin = PoissonRejection.unitUniform := by
  have h : clampCoin =ᵐ[PoissonRejection.unitUniform] id := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    exact clampCoin_eq hc
  rw [Measure.map_congr h, Measure.map_id]

def attemptTransport (P : ScoreStepParameters) (s : ScoreCachedState d)
    (a : ScoreAttemptSeed d) : ScoreAttemptSeed d := (scoreProposal (d := d) P s a.1, a.2)

def safeAttemptTransport (P : ScoreStepParameters) (s : ScoreCachedState d)
    (a : ScoreAttemptSeed d) : ScoreAttemptSeed d :=
  (scoreProposal (d := d) P s a.1, (a.2.1, (a.2.2.1, clampCoin a.2.2.2)))

def callTransport (P : ScoreStepParameters) (s : ScoreCachedState d)
    (w : ScoreCallSeed d) : ScoreCallSeed d := fun n => safeAttemptTransport (d := d) P s (w n)

@[fun_prop] theorem measurable_attemptTransport (P : ScoreStepParameters) :
    Measurable (fun p : ScoreCachedState d × ScoreAttemptSeed d =>
      attemptTransport (d := d) P p.1 p.2) := by unfold attemptTransport; fun_prop

@[fun_prop] theorem measurable_safeAttemptTransport (P : ScoreStepParameters) :
    Measurable (fun p : ScoreCachedState d × ScoreAttemptSeed d =>
      safeAttemptTransport (d := d) P p.1 p.2) := by unfold safeAttemptTransport; fun_prop

@[fun_prop] theorem measurable_callTransport (P : ScoreStepParameters) :
    Measurable (fun p : ScoreCachedState d × ScoreCallSeed d => callTransport (d := d) P p.1 p.2) := by
  unfold callTransport
  fun_prop

theorem attemptTransport_law (P : ScoreStepParameters) (s : ScoreCachedState d) :
    (scoreAttemptLaw d P).map (attemptTransport (d := d) P s) =
      PoissonRejection.attemptLaw (arcGaussian (scoreCenter (d := d) P s) P.variance)
        (scoreRowLaw d) P.rate := by
  unfold scoreAttemptLaw PoissonRejection.attemptLaw
  change ((_ : Measure (Euc d)).prod _).map (Prod.map (scoreProposal (d := d) P s) id) = _
  rw [← Measure.map_prod_map _ _ (by unfold scoreProposal; fun_prop) measurable_id,
    Measure.map_id]
  rfl

theorem safeAttemptTransport_law (P : ScoreStepParameters) (s : ScoreCachedState d) :
    (scoreAttemptLaw d P).map (safeAttemptTransport (d := d) P s) =
      PoissonRejection.attemptLaw (arcGaussian (scoreCenter (d := d) P s) P.variance)
        (scoreRowLaw d) P.rate := by
  unfold scoreAttemptLaw PoissonRejection.attemptLaw
  change ((_ : Measure (Euc d)).prod _).map
    (Prod.map (scoreProposal (d := d) P s) (Prod.map id (Prod.map id clampCoin))) = _
  rw [← Measure.map_prod_map _ _ (by unfold scoreProposal; fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id measurable_clampCoin,
    Measure.map_id, Measure.map_id, unitUniform_map_clampCoin]
  rfl

theorem callTransport_law (P : ScoreStepParameters) (s : ScoreCachedState d) :
    (scoreCallLaw d P).map (callTransport (d := d) P s) =
      Measure.infinitePi (fun _ : ℕ => PoissonRejection.attemptLaw
        (arcGaussian (scoreCenter (d := d) P s) P.variance) (scoreRowLaw d) P.rate) := by
  unfold scoreCallLaw callTransport
  have hm : Measurable (safeAttemptTransport (d := d) P s) :=
    by unfold safeAttemptTransport scoreProposal; fun_prop
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => scoreAttemptLaw d P)
    (f := fun _ => safeAttemptTransport (d := d) P s) (fun _ => hm)]
  simp_rw [safeAttemptTransport_law]

def sourceAccepted (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) : Set (ScoreAttemptSeed d) :=
  PoissonRejection.accepted
    (fun p => oracleRowWeight (d := d) P f ((s,p.1),p.2)) P.clipping

def scoreCallHalts (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) (w : ScoreCallSeed d) : Prop :=
  ∃ n, callTransport (d := d) P s w n ∈ sourceAccepted (d := d) P f s

def scoreCallResult (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) (w : ScoreCallSeed d) : Euc d :=
  PoissonRejection.firstOutput (sourceAccepted (d := d) P f s) Prod.fst 0 (callTransport (d := d) P s w)

def scoreCallEstimatorCount (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) (w : ScoreCallSeed d) : ℝ≥0∞ :=
  PoissonRejection.totalCost (sourceAccepted (d := d) P f s)
    (fun a => (a.2.1 : ℝ≥0∞)) (callTransport (d := d) P s w)

private theorem measurable_totalCost {Y : Type*} [MeasurableSpace Y]
    (A : Set Y) (hA : MeasurableSet A) (c : Y → ℝ≥0∞) (hc : Measurable c) :
    Measurable (PoissonRejection.totalCost A c) := by
  classical
  unfold PoissonRejection.totalCost
  apply Measurable.tsum
  intro n
  exact (hc.comp (measurable_pi_apply n)).ite (by measurability) measurable_const

/-- Actual fixed-seed law, null nontermination, and full-batch estimator count. -/
theorem scoreCall_spec (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (s : ScoreCachedState d) :
    (scoreCallLaw d P).map (scoreCallResult (d := d) P f s) =
      (arcGaussian (scoreCenter (d := d) P s) P.variance).tilted
        (fun x => ∫ a, oracleRowWeight (d := d) P f ((s,x),a) ∂scoreRowLaw d) ∧
    scoreCallLaw d P {w | ¬ scoreCallHalts (d := d) P f s w} = 0 ∧
    (∫⁻ w, scoreCallEstimatorCount (d := d) P f s w ∂scoreCallLaw d P) ≤
      ENNReal.ofReal (2*P.clipping*Real.exp (2*P.clipping)) := by
  let Q := Kernel.const Unit (arcGaussian (scoreCenter (d := d) P s) P.variance)
  let W : (Unit × Euc d) × ScoreRowSeed d → ℝ :=
    fun p => oracleRowWeight (d := d) P f ((s,p.1.2),p.2)
  have hW : Measurable W :=
    (measurable_oracleRowWeight (d := d) P f hf).comp (by fun_prop)
  have hb : ∀ (u : Unit) (x : Euc d) (a : ScoreRowSeed d),
      |W ((u,x),a)| ≤ P.clipping := by
    intro u x a
    exact rowWeight_abs_le P s x a (f (rowQuery (d := d) P s x a))
  obtain ⟨R, hR, h⟩ := PoissonRejection.poisson_rejection_output Q (scoreRowLaw d)
    W hW P.clipping P.clipping_pos hb (0 : Euc d)
  rcases h () with ⟨hmeas, hmap, htilt, _, _, _, hnever, _, _, _, hcost⟩
  let Λ := PoissonRejection.attemptLaw (arcGaussian (scoreCenter (d := d) P s) P.variance)
    (scoreRowLaw d) P.rate
  let ρ := Measure.infinitePi (fun _ : ℕ => Λ)
  let A := sourceAccepted (d := d) P f s
  let out := PoissonRejection.firstOutput A Prod.fst (0 : Euc d)
  have hA : MeasurableSet A :=
    PoissonRejection.measurable_accepted _
      ((measurable_oracleRowWeight (d := d) P f hf).comp (by fun_prop)) _
  have hmout : Measurable out := PoissonRejection.measurable_firstOutput A hA
    Prod.fst measurable_fst 0
  have htrans : Measurable (callTransport (d := d) P s) :=
    by unfold callTransport safeAttemptTransport scoreProposal; fun_prop
  have hlaw : (scoreCallLaw d P).map (callTransport (d := d) P s) = ρ := callTransport_law P s
  have hmap' : ρ.map out = R () := hmap
  have htilt' : R () = (arcGaussian (scoreCenter (d := d) P s) P.variance).tilted
      (fun x => ∫ a, oracleRowWeight (d := d) P f ((s,x),a) ∂scoreRowLaw d) := htilt
  have hnever' : ρ {w | ∀ n, w n ∉ A} = 0 := hnever
  have hcost' : (∫⁻ w, PoissonRejection.totalCost A
      (fun a => (a.2.1 : ℝ≥0∞)) w ∂ρ) ≤
      ENNReal.ofReal (2*P.clipping*Real.exp (2*P.clipping)) := hcost
  refine ⟨?_, ?_, ?_⟩
  · change (scoreCallLaw d P).map (out ∘ callTransport (d := d) P s) = _
    rw [← Measure.map_map hmout htrans, hlaw]
    exact hmap'.trans htilt'
  · have hN : MeasurableSet {w : ScoreCallSeed d | ∀ n, w n ∉ A} := by measurability
    have hn := congrArg (fun μ : Measure (ScoreCallSeed d) => μ {w | ∀ n, w n ∉ A}) hlaw
    rw [Measure.map_apply htrans hN, hnever'] at hn
    simpa only [scoreCallHalts, not_exists, Set.preimage_ofPred_eq] using hn
  · have hc := measurable_totalCost A hA (fun a : ScoreAttemptSeed d => (a.2.1 : ℝ≥0∞))
      (by fun_prop)
    have he := lintegral_map (μ := scoreCallLaw d P) hc htrans
    rw [hlaw] at he
    exact he.symm.trans_le hcost'

theorem measurableSet_sourceAccepted (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) :
    MeasurableSet {p : ScoreCachedState d × ScoreAttemptSeed d |
      p.2 ∈ sourceAccepted (d := d) P f p.1} := by
  have hprod (n : ℕ) : Measurable (fun p : ScoreCachedState d × ScoreAttemptSeed d =>
      ∏ i : Fin n, (P.clipping + oracleRowWeight (d := d) P f
        ((p.1,p.2.1),p.2.2.2.1 i.val)) / (2*P.clipping)) := by
    apply Finset.measurable_fun_prod
    intro i _
    have h : Measurable (fun p : ScoreCachedState d × ScoreAttemptSeed d =>
        oracleRowWeight (d := d) P f ((p.1,p.2.1),p.2.2.2.1 i.val)) :=
      (measurable_oracleRowWeight (d := d) P f hf).comp (by fun_prop)
    exact (measurable_const.add h).div_const _
  have hp := measurable_nat_select
    (show Measurable (fun p : ScoreCachedState d × ScoreAttemptSeed d => p.2.2.1) by fun_prop)
    hprod
  exact measurableSet_le (by fun_prop) hp

private theorem measurableSet_sourceHit (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) :
    MeasurableSet {p : ScoreCachedState d × ScoreCallSeed d |
      ∃ n, p.2 n ∈ sourceAccepted (d := d) P f p.1} := by
  have h (n : ℕ) : MeasurableSet {p : ScoreCachedState d × ScoreCallSeed d |
      p.2 n ∈ sourceAccepted (d := d) P f p.1} :=
    (measurableSet_sourceAccepted (d := d) P f hf).preimage
      (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion h

private theorem measurable_sourceFirstOutput (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (fun p : ScoreCachedState d × ScoreCallSeed d =>
      PoissonRejection.firstOutput (sourceAccepted (d := d) P f p.1) Prod.fst
        (0 : Euc d) p.2) := by
  classical
  let H : Set (ScoreCachedState d × ScoreCallSeed d) :=
    {p | ∃ n, p.2 n ∈ sourceAccepted (d := d) P f p.1}
  have hH : MeasurableSet H := measurableSet_sourceHit (d := d) P f hf
  have hsel : Measurable (fun p : H => (p.val.2 (Nat.find p.property)).1) := by
    apply Measurable.find (f := fun n (p : H) => (p.val.2 n).1)
      (p := fun n (p : H) => p.val.2 n ∈ sourceAccepted (d := d) P f p.val.1)
    · intro n; fun_prop
    · intro n
      have hm : Measurable (fun p : H => (p.val.1, p.val.2 n)) := by fun_prop
      exact (measurableSet_sourceAccepted (d := d) P f hf).preimage hm
  exact hsel.dite measurable_const hH

theorem measurable_scoreCallResult (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (fun p : ScoreCachedState d × ScoreCallSeed d =>
      scoreCallResult (d := d) P f p.1 p.2) := by
  exact (measurable_sourceFirstOutput (d := d) P f hf).comp
    (measurable_fst.prodMk (measurable_callTransport (d := d) P))

theorem measurableSet_scoreCallHalts (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : MeasurableSet {p : ScoreCachedState d × ScoreCallSeed d |
      scoreCallHalts (d := d) P f p.1 p.2} := by
  exact (measurableSet_sourceHit (d := d) P f hf).preimage
    (measurable_fst.prodMk (measurable_callTransport (d := d) P))

theorem measurable_scoreCallEstimatorCount (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (fun p : ScoreCachedState d × ScoreCallSeed d =>
      scoreCallEstimatorCount (d := d) P f p.1 p.2) := by
  classical
  have hcost : Measurable (fun p : ScoreCachedState d × ScoreCallSeed d =>
      PoissonRejection.totalCost (sourceAccepted (d := d) P f p.1)
        (fun a => (a.2.1 : ℝ≥0∞)) p.2) := by
    unfold PoissonRejection.totalCost
    apply Measurable.tsum
    intro n
    have hS : MeasurableSet {p : ScoreCachedState d × ScoreCallSeed d |
        ∀ i < n, p.2 i ∉ sourceAccepted (d := d) P f p.1} := by
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro _
      exact ((measurableSet_sourceAccepted (d := d) P f hf).preimage
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).compl
    exact (show Measurable (fun p : ScoreCachedState d × ScoreCallSeed d =>
      ((p.2 n).2.1 : ℝ≥0∞)) by fun_prop).ite hS measurable_const
  exact hcost.comp (measurable_fst.prodMk (measurable_callTransport (d := d) P))

theorem zero_count_accepts (P : ScoreStepParameters) (f : Query d → Euc d)
    (s : ScoreCachedState d) (a : ScoreAttemptSeed d) (hJ : a.2.1 = 0) :
    safeAttemptTransport (d := d) P s a ∈ sourceAccepted (d := d) P f s := by
  unfold sourceAccepted PoissonRejection.accepted
  simp only [Set.mem_ofPred_eq, safeAttemptTransport, hJ, Fin.prod_univ_zero]
  exact (clampCoin_mem a.2.2.2).2

theorem scoreCallEstimatorCount_eq_top_of_not_halts (P : ScoreStepParameters)
    (f : Query d → Euc d) (s : ScoreCachedState d) (w : ScoreCallSeed d)
    (h : ¬ scoreCallHalts (d := d) P f s w) :
    scoreCallEstimatorCount (d := d) P f s w = ⊤ := by
  classical
  have hn (n : ℕ) : callTransport (d := d) P s w n ∉ sourceAccepted (d := d) P f s :=
    fun ha => h ⟨n, ha⟩
  have hJ (n : ℕ) : 1 ≤ (w n).2.1 := by
    by_contra hc
    have hz : (w n).2.1 = 0 := by omega
    exact hn n (zero_count_accepts (d := d) P f s (w n) hz)
  apply top_unique
  calc
    ⊤ = ∑' _n : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ scoreCallEstimatorCount (d := d) P f s w := by
      unfold scoreCallEstimatorCount PoissonRejection.totalCost
      apply ENNReal.tsum_le_tsum
      intro n
      simp only [ite_eq_left (fun i (_hi : i < n) => hn i)]
      exact_mod_cast hJ n

def stepCachedState (P : ScoreStepParameters) (f : Query d → Euc d)
    (xPlus : Euc d) : ScoreCachedState d := (xPlus, f (cacheQuery (d := d) P xPlus))

def scoreStepResult (P : ScoreStepParameters) (f : Query d → Euc d)
    : Euc d × ScoreCallSeed d → Euc d :=
  (fun p : ScoreCachedState d × ScoreCallSeed d => scoreCallResult (d := d) P f p.1 p.2) ∘
    (fun p : Euc d × ScoreCallSeed d => (stepCachedState (d := d) P f p.1, p.2))

def scoreStepHalts (P : ScoreStepParameters) (f : Query d → Euc d)
    : Euc d × ScoreCallSeed d → Prop :=
  (fun p : ScoreCachedState d × ScoreCallSeed d => scoreCallHalts (d := d) P f p.1 p.2) ∘
    (fun p : Euc d × ScoreCallSeed d => (stepCachedState (d := d) P f p.1, p.2))

/-- One cached score, then every estimator score in every reached attempt. -/
def scoreStepCount (P : ScoreStepParameters) (f : Query d → Euc d)
    (xPlus : Euc d) (w : ScoreCallSeed d) : ℝ≥0∞ :=
  1 + scoreCallEstimatorCount (d := d) P f (stepCachedState (d := d) P f xPlus) w

theorem measurable_stepCachedState (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (stepCachedState (d := d) P f) :=
  measurable_id.prodMk (hf.comp (measurable_cacheQuery (d := d) P))

theorem measurable_scoreStepResult (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (scoreStepResult (d := d) P f) := by
  have hp : Measurable (fun p : Euc d × ScoreCallSeed d =>
      (stepCachedState (d := d) P f p.1, p.2)) :=
    ((measurable_stepCachedState (d := d) P f hf).comp measurable_fst).prodMk measurable_snd
  exact (measurable_scoreCallResult (d := d) P f hf).comp hp

theorem measurable_scoreStepCount (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : Measurable (fun p : Euc d × ScoreCallSeed d =>
      scoreStepCount (d := d) P f p.1 p.2) :=
  measurable_const.add ((measurable_scoreCallEstimatorCount (d := d) P f hf).comp
    (((measurable_stepCachedState (d := d) P f hf).comp measurable_fst).prodMk measurable_snd))

theorem measurableSet_scoreStepHalts (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : MeasurableSet {p : Euc d × ScoreCallSeed d |
      scoreStepHalts (d := d) P f p} := by
  have hp : Measurable (fun p : Euc d × ScoreCallSeed d =>
      (stepCachedState (d := d) P f p.1, p.2)) :=
    ((measurable_stepCachedState (d := d) P f hf).comp measurable_fst).prodMk measurable_snd
  exact (measurableSet_scoreCallHalts (d := d) P f hf).preimage hp

theorem scoreStepHalts_compl_null (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (xPlus : Euc d) :
    scoreCallLaw d P {w | ¬ scoreStepHalts (d := d) P f (xPlus,w)} = 0 :=
  (scoreCall_spec (d := d) P f hf (stepCachedState (d := d) P f xPlus)).2.1

theorem scoreStepResult_law (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (xPlus : Euc d) :
    (scoreCallLaw d P).map (fun w => scoreStepResult (d := d) P f (xPlus,w)) =
      (arcGaussian (scoreCenter (d := d) P (stepCachedState (d := d) P f xPlus))
        P.variance).tilted (fun x => ∫ a, oracleRowWeight (d := d) P f
          ((stepCachedState (d := d) P f xPlus,x),a) ∂scoreRowLaw d) :=
  (scoreCall_spec (d := d) P f hf (stepCachedState (d := d) P f xPlus)).1

theorem scoreStepCount_eq_top_of_not_halts (P : ScoreStepParameters)
    (f : Query d → Euc d) (xPlus : Euc d) (w : ScoreCallSeed d)
    (h : ¬ scoreStepHalts (d := d) P f (xPlus,w)) :
    scoreStepCount (d := d) P f xPlus w = ⊤ := by
  unfold scoreStepCount
  rw [scoreCallEstimatorCount_eq_top_of_not_halts P f _ w h, add_top]

theorem scoreStepCount_integral_le (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (xPlus : Euc d) :
    (∫⁻ w, scoreStepCount (d := d) P f xPlus w ∂scoreCallLaw d P) ≤
      1 + ENNReal.ofReal (2*P.clipping*Real.exp (2*P.clipping)) := by
  rw [show (fun w => scoreStepCount (d := d) P f xPlus w) =
    (fun w => (1 : ℝ≥0∞) + scoreCallEstimatorCount (d := d) P f
      (stepCachedState (d := d) P f xPlus) w) from rfl, lintegral_add_left measurable_const]
  simpa using add_le_add_left (scoreCall_spec (d := d) P f hf (stepCachedState (d := d) P f xPlus)).2.2 1

end DiffusionLower.Backup
