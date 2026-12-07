import DiffusionLower.Backup.Schedule
import DiffusionLower.Backup.ScoreMachineProbability

/-!
# The advertised numeric score-machine program

This instantiates the actual field-free score machine with the geometric
schedule, and proves adjacent physical variances, legal active queries,
initial seed law and final dilation. It contains no accuracy assumptions.
Statement review: `BACKUP-SCHEDULE-PROGRAM-CONTRACT.md`.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory

namespace DiffusionLower.Backup

def scheduledStepParameters (delta G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    (k : ℕ) : ScoreStepParameters where
  alpha := scheduleAlpha delta G k
  bar := scheduleMean delta G k
  sigmaSq := scheduleNoiseSq delta G k
  eta := scheduleEta delta G k
  clipping := B
  alpha_pos := scheduleAlpha_pos hd hG k
  bar_pos := scheduleMean_pos hd hG k
  sigmaSq_pos := scheduleNoiseSq_pos hd hG k
  eta_pos := scheduleEta_pos hd hG k
  clipping_pos := hB

def scheduledScoreProgram (delta T G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B) :
    ScoreMachineProgram (scheduleCount delta T G) where
  params k := scheduledStepParameters delta G B hd hG hB k.val
  clipping := B
  clipping_pos := hB
  common_clipping _ := rfl
  initialVariance := scheduleNoiseSq delta G (scheduleCount delta T G)
  initialVariance_pos := scheduleNoiseSq_pos hd hG _
  outputScale := Real.sqrt (1+delta)

theorem scheduledStepParameters_barPlus (delta G B : ℝ) (hd : 0 < delta)
    (hG : 1 ≤ G) (hB : 0 < B) (k : ℕ) :
    (scheduledStepParameters delta G B hd hG hB k).barPlus = scheduleMean delta G (k+1) :=
  (schedule_mean_recurrence hd hG k).symm

theorem scheduledStepParameters_sigmaPlusSq (delta G B : ℝ) (hd : 0 < delta)
    (hG : 1 ≤ G) (hB : 0 < B) (k : ℕ) :
    (scheduledStepParameters delta G B hd hG hB k).sigmaPlusSq = scheduleNoiseSq delta G (k+1) :=
  (schedule_noise_recurrence hd hG k).symm

theorem scheduledStepParameters_physicalTime (delta G B : ℝ) (hd : 0 < delta)
    (hG : 1 ≤ G) (hB : 0 < B) (k : ℕ) :
    (scheduledStepParameters delta G B hd hG hB k).physicalTime = scheduleTime delta G k :=
  schedule_effectiveVariance hd hG k

theorem scheduledStepParameters_physicalTimePlus (delta G B : ℝ) (hd : 0 < delta)
    (hG : 1 ≤ G) (hB : 0 < B) (k : ℕ) :
    (scheduledStepParameters delta G B hd hG hB k).physicalTimePlus = scheduleTime delta G (k+1) := by
  rw [ScoreStepParameters.physicalTimePlus,scheduledStepParameters_barPlus,
    scheduledStepParameters_sigmaPlusSq,schedule_effectiveVariance hd hG]

theorem scheduledScoreProgram_query_variance_ge {d : ℕ} (delta T G B : ℝ)
    (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    (seed : ScoreSamplerSeed d (scheduleCount delta T G)) (f : Query d → Euc d) (n : ℕ)
    (hactive : (scoreSamplerAlgorithm (scheduledScoreProgram delta T G B hd hG hB)).Active f seed n) :
    delta ≤ ((scoreSamplerAlgorithm (scheduledScoreProgram delta T G B hd hG hB)).nthQuery f seed n).1 := by
  apply scoreSamplerAlgorithm_query_variance_ge _ seed f n delta _ _ hactive
  · intro k
    change delta ≤ (scheduledStepParameters delta G B hd hG hB k.val).physicalTime
    rw [scheduledStepParameters_physicalTime]
    simpa only [scheduleTime_zero] using scheduleTime_monotone hd hG (Nat.zero_le k.val)
  · intro k
    change delta ≤ (scheduledStepParameters delta G B hd hG hB k.val).physicalTimePlus
    rw [scheduledStepParameters_physicalTimePlus]
    simpa only [scheduleTime_zero] using scheduleTime_monotone hd hG (Nat.zero_le (k.val+1))

theorem scheduledScoreProgram_initial_effective_variance (delta T G B : ℝ)
    (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B) :
    (scheduledScoreProgram delta T G B hd hG hB).initialVariance /
      (scheduleMean delta G (scheduleCount delta T G))^2 =
        scheduleTime delta G (scheduleCount delta T G) :=
  schedule_effectiveVariance hd hG _

theorem scheduledScoreProgram_initial_effective_variance_bounds (delta T G B : ℝ)
    (hd : 0 < delta) (hT : delta ≤ T) (hG : 1 ≤ G) (hB : 0 < B) :
    T ≤ (scheduledScoreProgram delta T G B hd hG hB).initialVariance /
      (scheduleMean delta G (scheduleCount delta T G))^2 ∧
    (scheduledScoreProgram delta T G B hd hG hB).initialVariance /
      (scheduleMean delta G (scheduleCount delta T G))^2 ≤ 2*T := by
  rw [scheduledScoreProgram_initial_effective_variance]
  exact ⟨schedule_terminal_ge hd hT hG,schedule_terminal_le_two hd hT hG⟩

def scheduledInitialPoint {d : ℕ} (delta T G : ℝ)
    (seed : ScoreSamplerSeed d (scheduleCount delta T G)) : Euc d :=
  Real.sqrt (scheduleNoiseSq delta G (scheduleCount delta T G)) • seed.1

theorem scheduledScoreProgram_initial_control {d : ℕ} (delta T G B : ℝ)
    (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    (seed : ScoreSamplerSeed d (scheduleCount delta T G)) :
    scoreMachineInitial (d := d) (scheduledScoreProgram delta T G B hd hG hB) seed =
      scoreMachineStart (d := d) (scheduledScoreProgram delta T G B hd hG hB)
        (scheduleCount delta T G) (le_refl _) (scheduledInitialPoint delta T G seed) :=
  scoreMachineInitial_eq_start _ seed

theorem scheduledScoreProgram_initial_law {d : ℕ} (delta T G B : ℝ)
    (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B) :
    (scoreSamplerLaw d (scheduledScoreProgram delta T G B hd hG hB)).map
      (scheduledInitialPoint (d := d) delta T G) =
      gaussianInitialization (d := d) (Real.sqrt (scheduleNoiseSq delta G (scheduleCount delta T G))) := by
  have hm : Measurable (fun g : Euc d =>
      Real.sqrt (scheduleNoiseSq delta G (scheduleCount delta T G)) • g) := by fun_prop
  rw [show scheduledInitialPoint (d := d) delta T G =
    (fun g : Euc d => Real.sqrt (scheduleNoiseSq delta G (scheduleCount delta T G)) • g) ∘ Prod.fst from rfl,
    ← Measure.map_map hm measurable_fst]
  simp only [scoreSamplerLaw,Measure.map_fst_prod,measure_univ,one_smul,gaussianInitialization]

theorem scheduledScoreProgram_outputScale (delta T G B : ℝ)
    (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B) :
    (scheduledScoreProgram delta T G B hd hG hB).outputScale = (scheduleMean delta G 0)⁻¹ := by
  simp [scheduledScoreProgram,scheduleMean]

end DiffusionLower.Backup
