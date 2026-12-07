import DiffusionLower.Companion.ProgramCorrectorMeasurability
import DiffusionLower.Companion.FiniteSeedHistory
import SqrtDiffusion.Algorithm.V3KLAuxFinal

/-!
# The actual auxiliary sampler on a fixed finite product seed

Every interval binds its literal cache evaluation to the stored corrector.
The complete program has no prior or field constructor argument. Its arbitrary
raw-prefix measurability, actual trace count and fixed seed pair law are proved
separately before identifying the existing auxiliary sampler law.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace DiffusionLower.Companion.AuxiliaryProgram
open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.Execution.ScoreProgram SqrtDiffusion.Algorithm.Execution.CorrectorV3
open SqrtDiffusion.Algorithm.V3KL SqrtDiffusion.Algorithm.V3KL.Aux
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.DirectApprox

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Seed (d : ℕ) (C R Lu eps : ℝ) (n : ℕ) :=
  E d × (Fin n → AuxSeed d C R Lu eps)

def seedLaw (d : ℕ) (C R Lu eps : ℝ) (n : ℕ) : Measure (Seed d C R Lu eps n) :=
  (stdGaussian (E d)).prod
    (Measure.pi fun _ : Fin n => subdivisionSeedLaw d (auxMd C R Lu eps) (auxK C R Lu eps))

instance (d : ℕ) (C R Lu eps : ℝ) (n : ℕ) :
    IsProbabilityMeasure (seedLaw d C R Lu eps n) := by
  unfold seedLaw
  infer_instance

variable {d : ℕ} (C R umin Lu eps : ℝ)

/-- Consume each chronological row once, retaining the actual intermediate vector. -/
def roundsProgram : (n : ℕ) → E d → (Fin n → AuxSeed d C R Lu eps) → ScoreProgram (Fin d) (E d)
  | 0, z, _ => .done z
  | n + 1, z, rows =>
      (roundsProgram n z (fun i => rows i.castSucc)).bind fun current =>
        auxStep C R umin Lu eps n current (rows (Fin.last n))

/-- The one physical rescaling agrees with the existing auxiliary sampler. -/
def auxiliaryProgram (delta : ℝ) (seed : Seed d C R Lu eps (max 1 ⌈Lu⌉₊)) :
    ScoreProgram (Fin d) (E d) :=
  (roundsProgram C R umin Lu eps (max 1 ⌈Lu⌉₊) seed.1 seed.2).map fun z => Real.sqrt delta • z

/-- The source interval uses exactly its returned cache, without another evaluation. -/
theorem auxStep_eq_stored (j : ℕ) (z : E d) (v : AuxSeed d C R Lu eps) :
    auxStep C R umin Lu eps j z v =
      (normalizedAsk (⟨auxTime umin Lu j, z⟩ : Oracle.ScoreEvaluation (ι := Fin d))).bind fun cache =>
        CachedLocalProgram.storedCorrectorProgram (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R z cache none
          (auxMd C R Lu eps) (auxK C R Lu eps) v := rfl

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

/-- Actual interval selectors are measurable on all raw reply prefixes. -/
theorem auxStep_family (j : ℕ) {z : Ω → E d} {v : Ω → AuxSeed d C R Lu eps}
    (hz : Measurable z) (hv : Measurable v) :
    ProgramMeasurability.FamilyMeasurable (fun a => auxStep C R umin Lu eps j (z a) (v a)) 0 := by
  have hq : Measurable (fun a : Ω => (⟨auxTime umin Lu j, z a⟩ : Oracle.ScoreEvaluation (ι := Fin d))) :=
    measurable_scoreQuery measurable_const hz
  have hcache := ProgramMeasurability.normalizedAsk hq
  have hnext := ProgramMeasurability.storedCorrector (auxMd C R Lu eps) (auxK C R Lu eps)
    (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R (hz.comp measurable_fst)
    (measurable_snd : Measurable (Prod.snd : Ω × E d → E d))
    (measurable_const : Measurable (fun _ : Ω × E d => (none : CoarseStored 2 (Fin d))))
    (hv.comp measurable_fst)
  have hh := ProgramMeasurability.bind _ _ 0 0 hcache hnext
  convert hh using 1
  funext a
  exact auxStep_eq_stored C R umin Lu eps j (z a) (v a)

 theorem roundsProgram_family (n : ℕ) :
    ProgramMeasurability.FamilyMeasurable
      (fun seed : Seed d C R Lu eps n => roundsProgram C R umin Lu eps n seed.1 seed.2) 0 := by
  induction n with
  | zero => exact ProgramMeasurability.done 0 measurable_fst
  | succ n ih =>
    have hproj : Measurable (fun seed : Seed d C R Lu eps (n + 1) =>
        (seed.1, fun i : Fin n => seed.2 i.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hp := ih.precomp hproj
    have hn := auxStep_family C R umin Lu eps n
      (measurable_snd : Measurable (Prod.snd : Seed d C R Lu eps (n + 1) × E d → E d))
      ((measurable_pi_apply (Fin.last n)).comp (measurable_snd.comp measurable_fst))
    exact ProgramMeasurability.bind _ _ 0 0 hp hn

 theorem auxiliaryProgram_family (delta : ℝ) :
    ProgramMeasurability.FamilyMeasurable (auxiliaryProgram (d := d) C R umin Lu eps delta) 0 :=
  ProgramMeasurability.map _ _ 0 0 (roundsProgram_family C R umin Lu eps (max 1 ⌈Lu⌉₊))
    (measurable_snd.const_smul (Real.sqrt delta))

variable (score : ℝ → E d → E d)

 theorem run_roundsProgram_succ (n : ℕ) (z : E d) (rows : Fin (n + 1) → AuxSeed d C R Lu eps) :
    run score (roundsProgram C R umin Lu eps (n + 1) z rows) =
      let prev := run score (roundsProgram C R umin Lu eps n z (fun i => rows i.castSucc))
      let next := run score (auxStep C R umin Lu eps n prev.1 (rows (Fin.last n)))
      (next.1, prev.2 ++ next.2) := by
  rw [roundsProgram, run_bind]

 theorem trace_length (hLu : 0 < Lu) (n : ℕ) (z : E d) (rows : Fin n → AuxSeed d C R Lu eps) :
    (run score (roundsProgram C R umin Lu eps n z rows)).2.length =
      ∑ j : Fin n, auxCalls C R Lu eps (rows j) := by
  induction n with
  | zero => simp [roundsProgram, run]
  | succ n ih =>
    rw [run_roundsProgram_succ]
    dsimp only
    rw [List.length_append, ih, run_auxStep_length score C R umin Lu eps
      (div_pos hLu (auxM_pos Lu)), Fin.sum_univ_castSucc]

/-- The actual interpreter pair; the count is its literal score-event trace. -/
def pairRun (n : ℕ) (seed : Seed d C R Lu eps n) : E d × ℕ :=
  let result := run score (roundsProgram C R umin Lu eps n seed.1 seed.2)
  (result.1, result.2.length)

 theorem pairRun_succ (hLu : 0 < Lu) (n : ℕ) (seed : Seed d C R Lu eps (n + 1)) :
    pairRun C R umin Lu eps score (n + 1) seed =
      let prev := pairRun C R umin Lu eps score n (seed.1, fun i => seed.2 i.castSucc)
      ((run score (auxStep C R umin Lu eps n prev.1 (seed.2 (Fin.last n)))).1,
        prev.2 + auxCalls C R Lu eps (seed.2 (Fin.last n))) := by
  unfold pairRun
  rw [run_roundsProgram_succ]
  dsimp only
  rw [List.length_append, run_auxStep_length score C R umin Lu eps (div_pos hLu (auxM_pos Lu))]

variable (hscore : Measurable (Function.uncurry score))

include hscore in
 theorem measurable_pairRun (hLu : 0 < Lu) (n : ℕ) :
    Measurable (pairRun (d := d) C R umin Lu eps score n) := by
  induction n with
  | zero => exact measurable_fst.prodMk measurable_const
  | succ n ih =>
    have hproj : Measurable (fun seed : Seed d C R Lu eps (n + 1) =>
        (seed.1, fun i : Fin n => seed.2 i.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hp := ih.comp hproj
    have hf := (measurable_auxStepMap score hscore C R umin Lu eps n).comp
      (hp.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
    convert hf using 1
    funext seed
    exact pairRun_succ C R umin Lu eps score hLu n seed

include hscore in
 theorem pairRun_law (hLu : 0 < Lu) (n : ℕ) :
    (seedLaw d C R Lu eps n).map (pairRun C R umin Lu eps score n) =
      auxRunLaw score C R umin Lu eps n := by
  induction n with
  | zero =>
    change (seedLaw d C R Lu eps 0).map ((fun z => (z, 0)) ∘ Prod.fst) = _
    have hm : Measurable (fun z : E d => (z, (0 : ℕ))) := measurable_id.prodMk measurable_const
    rw [← Measure.map_map hm measurable_fst]
    simp only [seedLaw, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  | succ n ih =>
    let F : (E d × ℕ) × AuxSeed d C R Lu eps → E d × ℕ := fun p =>
      ((run score (auxStep C R umin Lu eps n p.1.1 p.2)).1, p.1.2 + auxCalls C R Lu eps p.2)
    have hF : Measurable F := measurable_auxStepMap score hscore C R umin Lu eps n
    have hp := measurable_pairRun C R umin Lu eps score hscore hLu n
    have hs : Measurable (fun seed : Seed d C R Lu eps (n + 1) =>
        ((seed.1, fun i : Fin n => seed.2 i.castSucc), seed.2 (Fin.last n))) :=
      (measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
        ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have hm : Measurable (fun p : Seed d C R Lu eps n × AuxSeed d C R Lu eps =>
        F (pairRun C R umin Lu eps score n p.1, p.2)) := hF.comp (hp.prodMap measurable_id)
    calc
      _ = ((seedLaw d C R Lu eps n).prod
          (subdivisionSeedLaw d (auxMd C R Lu eps) (auxK C R Lu eps))).map
          (fun p => F (pairRun C R umin Lu eps score n p.1, p.2)) := by
        simp only [seedLaw]
        rw [← FiniteSeedHistory.split_law (stdGaussian (E d))
          (subdivisionSeedLaw d (auxMd C R Lu eps) (auxK C R Lu eps)) n, Measure.map_map hm hs]
        congr 1
        funext seed
        exact pairRun_succ C R umin Lu eps score hLu n seed
      _ = (((seedLaw d C R Lu eps n).map (pairRun C R umin Lu eps score n)).prod
          (subdivisionSeedLaw d (auxMd C R Lu eps) (auxK C R Lu eps))).map F := by
        have hh := Measure.map_prod_map (seedLaw d C R Lu eps n)
          (subdivisionSeedLaw d (auxMd C R Lu eps) (auxK C R Lu eps)) hp measurable_id
        simp only [Measure.map_id] at hh
        rw [hh, Measure.map_map hF (hp.prodMap measurable_id)]
        rfl
      _ = _ := by
        rw [ih]
        simp only [auxRunLaw, chainLaw_succ]
        rw [dispatch_prod_map _ _ F hF]
        congr 1
        funext x
        exact (auxStepKernel_apply score hscore C R umin Lu eps n x).symm

include hscore in
 theorem auxiliaryProgram_law (hLu : 0 < Lu) (delta : ℝ) :
    (seedLaw d C R Lu eps (max 1 ⌈Lu⌉₊)).map
      (fun seed => let result := run score (auxiliaryProgram C R umin Lu eps delta seed)
        (result.1, result.2.length)) =
      (auxSampler score hscore delta C R umin Lu eps : Measure (E d × ℕ)) := by
  change _ = (auxRunLaw score C R umin Lu eps (max 1 ⌈Lu⌉₊)).map
    (fun pair => (Real.sqrt delta • pair.1, pair.2))
  rw [← pairRun_law C R umin Lu eps score hscore hLu,
    Measure.map_map (by fun_prop) (measurable_pairRun C R umin Lu eps score hscore hLu _)]
  congr 1
  funext seed
  simp only [auxiliaryProgram, run_map, pairRun, Function.comp_def]

end DiffusionLower.Companion.AuxiliaryProgram
