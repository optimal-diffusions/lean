import DiffusionLower.Backup.VariancePreserving
import SqrtDiffusion.Oracle.NormalizedField
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxFailEvals
import SqrtDiffusion.Parameters.Schedules

/-!
# Original lower-bound inputs in the companion's normalization

The physical field and prior are unchanged. The normalized error transfer uses
`Oracle.normalized_score_error_lintegral`, the prior bounds use the proved
`Backup.admissible_*` suppliers, and the score identity uses the actual physical
posterior from `Dense.PhysicalChannel`. No sampler, accuracy, or cost premise
is introduced here. The data and schedule constructors depend only on public
parameters, before an input is selected.

Statement review: the independent section-6 branch audit approved this contract
on 2026-10-18; the coordinator released it in
`docs/lower/implementation/SECTION6-UNBLOCKING-PLAN.md`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Companion

open SqrtDiffusion

variable {d : ℕ}

/-- The physical noise variance corresponding to a permitted upper time remains
in the lower model's promised domain. -/
theorem delta_le_noiseVariance {delta u : ℝ} (hdelta : 0 < delta)
    (hu : u ≤ -Real.log delta / 2) : delta ≤ Oracle.noiseVariance u := by
  rw [Oracle.noiseVariance, ← Real.exp_log hdelta]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Both developments use the same physical Gaussian convolution. -/
theorem physicalOutputLaw_eq_smoothed (prior : Measure (Euc d)) (u : ℝ) :
    Oracle.physicalOutputLaw prior u = smoothed prior (Oracle.noiseVariance u) := by
  rw [Oracle.physicalOutputLaw_eq_gaussian_convolution]
  rw [Oracle.noiseScale_eq_sqrt]
  rfl

/-- Identification of the literal physical score, including its scaling. -/
theorem physicalScore_eq_exactScore (prior : Measure (Euc d)) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (u : ℝ) (x : Euc d) :
    Oracle.physicalScore prior u x = exactScore prior (Oracle.noiseVariance u) x := by
  have hinv : (Oracle.noiseScale u)⁻¹ = Real.exp u := by
    simp [Oracle.noiseScale, Real.exp_neg]
  have hmean : Channel.posteriorMean prior u ((Oracle.noiseScale u)⁻¹ • x) =
      (Oracle.noiseScale u)⁻¹ • Dense.PhysicalChannel.posteriorMean prior
        (Oracle.noiseVariance u) x := by
    rw [Channel.posteriorMean_eq_smul_integral]
    simp only [Dense.PhysicalChannel.posteriorMean, Dense.PhysicalChannel.posterior,
      ← Oracle.noiseScale_eq_sqrt, hinv, Channel.posterior, Channel.scaledPosterior_apply]
  have ht : 0 < Oracle.noiseVariance u := Real.exp_pos _
  rw [Dense.PhysicalChannel.exactScore_eq prior hmem ht]
  unfold Oracle.physicalScore
  rw [hmean, ← smul_sub, smul_smul]
  congr 1
  rw [← pow_two, inv_pow, Oracle.noiseScale_sq]

/-- The lower model's admissible field gives the companion's entire time-wise
normalized score error assumption. -/
theorem admissibleField_scoreErrorAssumption {D delta esc : ℝ}
    {prior : Measure (Euc d)} [IsProbabilityMeasure prior] {score : Field d}
    (hdelta : 0 < delta) (hprior : IsAdmissiblePrior d D delta prior)
    (hscore : IsAdmissibleField d delta esc prior score) :
    Algorithm.DirectApprox.ScoreErrorAssumption prior (Oracle.normalizedField score)
      (-Real.log delta / 2) esc := by
  intro u hu
  change (∫⁻ z, ENNReal.ofReal (‖Oracle.normalizedField score u z -
    Channel.posteriorMean prior u z‖ ^ 2) ∂Channel.outputLaw prior u) ≤ _
  rw [Oracle.normalized_score_error_lintegral, physicalOutputLaw_eq_smoothed]
  simp_rw [physicalScore_eq_exactScore prior (Backup.admissible_memLp_two hprior)]
  exact hscore.score_error _ (delta_le_noiseVariance hdelta hu)

/-- Public parameters packaged for the upper theorem. -/
def problemData (d : ℕ) (D delta xi : ℝ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hDd : D ≤ (d : ℝ)) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hxi : 0 < xi) (hxi1 : xi < 1 / 4) : Parameters.ProblemData where
  d := d
  dstar := D
  delta := delta
  xi := xi
  two_le_d := hd
  one_le_dstar := hD
  dstar_le_d := hDd
  delta_pos := hdelta
  delta_le_one := hdelta1
  xi_pos := hxi
  xi_lt_quarter := hxi1

/-- The complexity parameter imposes exactly the companion's advertised range. -/
def referenceSchedule (c : Parameters.Constants) (data : Parameters.ProblemData)
    (n : ℝ) (hn : Real.sqrt data.dstar ≤ n) (hnD : n ≤ data.dstar) :
    Parameters.ReferenceSchedule c data := ⟨n, hn, hnD⟩

section Input

variable {D delta esc : ℝ} (I : Input d D delta esc)

theorem input_memLp : MemLp id 2 I.prior :=
  Backup.admissible_memLp_two I.prior_ok

theorem input_moment_bound : ∫ x, ‖x‖ ^ 2 ∂I.prior ≤ (d : ℝ) :=
  Backup.admissible_integral_norm_sq_le I.prior_ok

theorem input_score_measurable : Measurable (Function.uncurry I.field) :=
  I.field_ok.measurable

theorem input_scoreErrorAssumption (hdelta : 0 < delta) :
    Algorithm.DirectApprox.ScoreErrorAssumption I.prior (Oracle.normalizedField I.field)
      (-Real.log delta / 2) esc :=
  admissibleField_scoreErrorAssumption hdelta I.prior_ok I.field_ok

theorem input_intrinsic : Channel.intrinsicDimension (Fintype.card (Fin d)) delta
    I.prior.support ≤ D := by
  simpa only [Fintype.card_fin] using I.prior_ok.intrinsic

/-- The terminal target is the same product-map law used by the upper headline. -/
theorem input_target : I.target = (I.prior.prod (stdGaussian (Euc d))).map
    (fun p => p.1 + Real.sqrt delta • p.2) := rfl

end Input
end DiffusionLower.Companion
