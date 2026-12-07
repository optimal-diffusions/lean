import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgAccepted
import SqrtDiffusion.Algorithm.V3ClaimAWireCallsProg

/-!
# A local score program retaining its computed cache and predictor

The actual KL coarse precursor already returns its cache, stored array, and
acceptance decision. This program passes those returned values directly to the
existing transformed-clock corrector. Neither constructor takes a score field
or a prior. Rejected precursors issue no corrector calls.

This is an execution bridge to the current transformed-clock implementation,
not a physical-time supplier or an accuracy theorem. Global history-law and
raw-prefix measurability obligations remain separate. The statement contract
received independent review and coordinator release in the Section 6 plan.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.Execution.CorrectorV3
open SqrtDiffusion.Simulation.OneCoin

namespace DiffusionLower.Companion.CachedLocalProgram

variable {d J : ℕ}

/-- The existing corrector, constructed from values already in memory. -/
def storedCorrectorProgram (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z cache : EuclideanSpace ℝ (Fin d)) (stored : CoarseStored J (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) :
    ScoreProgram (Fin d) (EuclideanSpace ℝ (Fin d)) :=
  (correctorEqualSubdivision d M k hJ s h eta R z cache (Sum.inr stored)
    (correctorClock eta h) 0 seeds).map
    (fun result => retardedReturn hJ s h eta z cache (Sum.inr stored) result.1)

theorem storedCorrectorProgram_atMost (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z cache : EuclideanSpace ℝ (Fin d)) (stored : CoarseStored J (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) (hk : 0 < k)
    (hclock : 0 ≤ correctorClock eta h) :
    CallsAtMost (k * M) (storedCorrectorProgram hJ s h eta R z cache stored M k seeds) := by
  have hb := (correctorEqualSubdivision_exactCalls d M k hJ s h eta R z cache
    (Sum.inr stored) (correctorClock eta h) 0 seeds hk hclock le_rfl).atMost
  have hc : subdivisionCalls d M (correctorClock eta h / (k : ℝ)) (List.ofFn seeds) ≤ k * M := by
    simpa only [List.length_ofFn] using
      subdivisionCalls_le d M (correctorClock eta h / (k : ℝ)) (List.ofFn seeds)
  exact (hb.mono hc).map _

abbrev LocalResult (P : DirApproxParams) (d : ℕ) :=
  DirApproxV3KLCoarseResult P (Fin d) × Option (EuclideanSpace ℝ (Fin d))

/-- Run all original predictor/test stages, then use their returned cache and
stored curve in the corrector precisely when they accept. -/
def localProgram (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d)) (sd : DirApproxV3KLSeeds P (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) : ScoreProgram (Fin d) (LocalResult P d) :=
  (dirApproxV3KLCoarseProgram P hJ hNv s h z sd).bind fun prepared =>
    if prepared.accepted then
      (storedCorrectorProgram hJ s h eta R z prepared.prefixResult.cache prepared.stored M k seeds).map
        (fun endpoint => (prepared, some endpoint))
    else .done (prepared, none)

/-- Exact output and complete raw trace, including every rejecting-stage call. -/
theorem run_localProgram (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d)) (sd : DirApproxV3KLSeeds P (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    run score (localProgram P hJ hNv s h eta R z sd M k seeds) =
      let precursor := run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)
      if precursor.1.accepted then
        let correction := run score (storedCorrectorProgram hJ s h eta R z
          precursor.1.prefixResult.cache precursor.1.stored M k seeds)
        ((precursor.1, some correction.1), precursor.2 ++ correction.2)
      else ((precursor.1, none), precursor.2) := by
  simp only [localProgram, run_bind]
  split <;> simp only [run_map, run, List.append_nil]

/-- A bound on every raw-reply path, including early rejection. -/
theorem localProgram_atMost (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d)) (sd : DirApproxV3KLSeeds P (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) (hk : 0 < k)
    (hclock : 0 ≤ correctorClock eta h) :
    CallsAtMost (dirApproxV3KLCoarseAllowance P + k * M)
      (localProgram P hJ hNv s h eta R z sd M k seeds) := by
  apply (dirApproxV3KLCoarseProgram_atMost P hJ hNv s h z sd).bind
  intro prepared
  split
  · exact (storedCorrectorProgram_atMost hJ s h eta R z prepared.prefixResult.cache
      prepared.stored M k seeds hk hclock).map _
  · exact .done _ _

/-- The complete precursor retains precisely the prefix record it executed. -/
theorem precursor_prefix (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h : ℝ) (z : EuclideanSpace ℝ (Fin d)) (sd : DirApproxV3KLSeeds P (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).prefixResult =
      dirApproxV3KLPrefixPotential P s h z sd score := by
  unfold dirApproxV3KLCoarsePotential
  generalize dirApproxV3KLPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected => rfl
  | eulerRejected => rfl
  | klRejected => rfl
  | ready =>
    dsimp only
    split_ifs <;> rfl

/-- No fresh oracle evaluation is needed to supply the corrector's cached mean. -/
theorem precursor_cache (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h : ℝ) (z : EuclideanSpace ℝ (Fin d)) (sd : DirApproxV3KLSeeds P (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : 0 < P.a) :
    (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).1.prefixResult.cache =
      Oracle.normalizedField score s z := by
  rw [run_dirApproxV3KLCoarseProgram P hJ hNv s h z sd score ha, precursor_prefix]
  exact dirApproxV3KLPrefixPotential_cache P s h z sd score

/-- The boundary step stores its single evaluated cache before constructing
the corrector with the Euler predictor. -/
def boundaryProgram (hJ : 2 ≤ J) (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) : ScoreProgram (Fin d) (EuclideanSpace ℝ (Fin d)) :=
  (dirApproxV3CacheProgram s z).bind fun cache =>
    storedCorrectorProgram hJ s h eta R z cache none M k seeds

theorem run_boundaryProgram (hJ : 2 ≤ J) (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    run score (boundaryProgram hJ s h eta R z M k seeds) =
      let correction := run score (storedCorrectorProgram hJ s h eta R z
        (Oracle.normalizedField score s z) none M k seeds)
      (correction.1, [scoreEvent score (dirApproxV3CacheEvaluation s z)] ++ correction.2) := by
  rw [boundaryProgram, run_bind, run_dirApproxV3CacheProgram]

theorem boundaryProgram_atMost (hJ : 2 ≤ J) (s h eta R : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (M k : ℕ) (seeds : Fin k → Seed d M) (hk : 0 < k)
    (hclock : 0 ≤ correctorClock eta h) :
    CallsAtMost (1 + k * M) (boundaryProgram hJ s h eta R z M k seeds) :=
  (dirApproxV3CacheProgram_exactCalls s z).atMost.bind _
    (fun cache => storedCorrectorProgram_atMost hJ s h eta R z cache none M k seeds hk hclock)

section Table

open SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- On accepted valid coarse items, the retained data construct exactly the
current wired corrector program. This is a pointwise program identity. -/
theorem retained_corrector_eq (p : Σ _ : ℕ, ℕ) (z : Pt (T.S data sched))
    (sd : Seeds (T.S data sched)) (seeds : CΩ T data sched)
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hv : Item.valid (T.S data sched) (Item.coarse p))
    (hacc : (run score (dirApproxV3KLCoarseProgram
      (schedParams (T.S data sched) ((Gr (T.S data sched)).mesh p.1))
      (schedParams_two_le_J (T.S data sched) _) (schedParams_Nval_pos (T.S data sched) _)
      ((Gr (T.S data sched)).start p) ((Gr (T.S data sched)).mesh p.1) z
      (dirApproxV3KLToSeeds (seedAt (T.S data sched) sd p)))).1.accepted = true) :
    let prepared := (run score (dirApproxV3KLCoarseProgram
      (schedParams (T.S data sched) ((Gr (T.S data sched)).mesh p.1))
      (schedParams_two_le_J (T.S data sched) _) (schedParams_Nval_pos (T.S data sched) _)
      ((Gr (T.S data sched)).start p) ((Gr (T.S data sched)).mesh p.1) z
      (dirApproxV3KLToSeeds (seedAt (T.S data sched) sd p)))).1
    storedCorrectorProgram (schedParams_two_le_J (T.S data sched) _)
      (cS T data sched (Item.coarse p)) (cH T data sched (Item.coarse p))
      (cEta T data sched (Item.coarse p)) (cR T data sched (Item.coarse p)) z
      prepared.prefixResult.cache prepared.stored
      (cM T data sched (Item.coarse p)) (cK T data sched (Item.coarse p)) (seeds (Item.coarse p)) =
        corrProg T data sched score (Item.coarse p) (z, sd) seeds := by
  dsimp only
  have ha := (T.S data sched).prec_pos ((Gr (T.S data sched)).mesh p.1)
  rw [precursor_cache _ _ _ _ _ _ _ score ha]
  have hrun := run_dirApproxV3KLCoarseProgram
    (schedParams (T.S data sched) ((Gr (T.S data sched)).mesh p.1))
    (schedParams_two_le_J (T.S data sched) _) (schedParams_Nval_pos (T.S data sched) _)
    ((Gr (T.S data sched)).start p) ((Gr (T.S data sched)).mesh p.1) z
    (dirApproxV3KLToSeeds (seedAt (T.S data sched) sd p)) score ha
  have hpot := hacc
  rw [hrun] at hpot
  have hs := coarseStoredK_eq_of_accepted (T.S data sched)
    ((Gr (T.S data sched)).mesh p.1) score ((Gr (T.S data sched)).start p)
    (z, seedAt (T.S data sched) sd p) hpot
  change (dirApproxV3KLCoarsePotential _ _ _ _ _ _ _ _).stored = _ at hs
  rw [hrun, hs, corrProg, ite_eq_left hv]
  simp only [cMean, cStored, Item.coarse, Item.toCoarse, ↓reduceIte, dirApproxV3Cache]
  rfl

/-- A boundary step's single cache call is included before the exact existing
corrector trace. The returned vector agrees pointwise with that corrector. -/
theorem boundary_eq_wired_run (b : ℕ) (z : Pt (T.S data sched))
    (sd : Seeds (T.S data sched)) (seeds : CΩ T data sched)
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hv : Item.valid (T.S data sched) (Item.bnd b)) :
    run score (boundaryProgram (T.S data sched).sched.common.two_le_J
      (cS T data sched (Item.bnd b)) (cH T data sched (Item.bnd b))
      (cEta T data sched (Item.bnd b)) (cR T data sched (Item.bnd b)) z
      (cM T data sched (Item.bnd b)) (cK T data sched (Item.bnd b)) (seeds (Item.bnd b))) =
        let correction := run score (corrProg T data sched score (Item.bnd b) (z, sd) seeds)
        (correction.1,
          [scoreEvent score (dirApproxV3CacheEvaluation (cS T data sched (Item.bnd b)) z)] ++ correction.2) := by
  rw [run_boundaryProgram]
  have he : storedCorrectorProgram (T.S data sched).sched.common.two_le_J
      (cS T data sched (Item.bnd b)) (cH T data sched (Item.bnd b))
      (cEta T data sched (Item.bnd b)) (cR T data sched (Item.bnd b)) z
      (Oracle.normalizedField score (cS T data sched (Item.bnd b)) z) none
      (cM T data sched (Item.bnd b)) (cK T data sched (Item.bnd b)) (seeds (Item.bnd b)) =
        corrProg T data sched score (Item.bnd b) (z, sd) seeds := by
    rw [corrProg, ite_eq_left hv]
    simp only [cMean, cStored, Item.bnd]
    rfl
  rw [he]

end Table

end DiffusionLower.Companion.CachedLocalProgram
