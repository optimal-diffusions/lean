import SqrtDiffusion.Algorithm.Execution.ExecutedKLReplica
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgMeasurable
import SqrtDiffusion.Tests.ApproxMoment.KLReplicaMeasurable

/-! Measurability of the actual reached individual-replica exception. Only the
Gaussian coordinates read by the prefix need be measurable; unused future seed
fields do not enter either its reachability or its error. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem prefixKLTestReached_run_iff
    (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (ha : 0<P.a) :
    prefixKLTestReached (run score (dirApproxV3KLPrefixProgram P s h z sd)).1↔
      approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
        P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L=true ∧
      ∀l : Fin (P.J+1),dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s z)
        (dirApproxV3KLEulerPotentialRecord P s h z (Oracle.normalizedField score s z) sd score l)=true := by
  rw [run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  rw [←dirApproxV3KLEulerBlockPotential_flag_iff]
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential
  dsimp only
  split_ifs <;> simp_all [prefixKLTestReached]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_prefixKLReplicaFailure_run
    (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h η : ℝ) (hh : 0≤h) (ha : 0<P.a)
    (score : ℝ→E→E) (hscore : Measurable (Function.uncurry score))
    (z : Ω→E) (hz : Measurable z) (sd : Ω→DirApproxV3KLSeeds P ι)
    (hG : ∀i j,Measurable (fun ω => (sd ω).gauss i j)) :
    MeasurableSet {ω | prefixKLReplicaFailure prior P s h (z ω) η
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} := by
  have hc : Measurable (fun ω => Oracle.normalizedField score s (z ω)) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)
  have hg (j : Fin (P.J+2)) : Measurable (fun ω => dirApproxV3KLDirs (sd ω) j) :=
    measurable_pi_iff.mpr fun i => hG i j
  have hstart : Measurable (fun ω => approxAccepts
      (dirApproxV3KLCovRecordOf score s P.a (z ω) (Oracle.normalizedField score s (z ω))
        P.Jcov (dirApproxV3KLDirs (sd ω) 0)).run.statistic P.κmom P.L) :=
    approxMeasurable_accepts (dirApproxV3KLMeasurable_covStatistic score hscore s P.a P.Jcov hz hc (hg 0)) _ _
  have heuler (l : Fin (P.J+1)) : Measurable (fun ω =>
      dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s (z ω))
        (dirApproxV3KLEulerPotentialRecord P s h (z ω) (Oracle.normalizedField score s (z ω)) (sd ω) score l)) := by
    have hx : Measurable (fun ω => dirApproxV3KLPoint P h (z ω) (Oracle.normalizedField score s (z ω)) l.succ) := by
      unfold dirApproxV3KLPoint Tests.approxKLPoint
      exact hz.add (hc.const_smul (Tests.approxKLScale (Real.exp (3*h)) P.J l.succ-1))
    have hcen : Measurable (fun ω => dirApproxV3KLCenter P h (Oracle.normalizedField score s (z ω)) l.succ) := by
      unfold dirApproxV3KLCenter
      exact hc.const_smul (dirApproxV3KLScale P h l.succ)
    exact approxMeasurable_accepts (dirApproxV3KLMeasurable_momentStatistic score hscore
      (dirApproxV3KLTime P s h l.succ) P.a (dirApproxV3KLScale P h l.succ) P.Jcov
      hx hcen hc (hg l.succ)) _ _
  have hreach : MeasurableSet {ω | prefixKLTestReached
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} := by
    have heq : {ω | prefixKLTestReached
        (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1}=
        {ω | approxAccepts (dirApproxV3KLCovRecordOf score s P.a (z ω)
          (Oracle.normalizedField score s (z ω)) P.Jcov (dirApproxV3KLDirs (sd ω) 0)).run.statistic P.κmom P.L=true} ∩
        ⋂l : Fin (P.J+1),{ω | dirApproxV3KLEulerAccept P h (Oracle.normalizedField score s (z ω))
          (dirApproxV3KLEulerPotentialRecord P s h (z ω) (Oracle.normalizedField score s (z ω)) (sd ω) score l)=true} := by
      ext ω
      simpa only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq] using
        prefixKLTestReached_run_iff P s h (z ω) (sd ω) score ha
    rw [heq]
    exact (hstart (measurableSet_singleton true)).inter
      (MeasurableSet.iInter fun l => heuler l (measurableSet_singleton true))
  have herr (i : Fin P.Jcov) : Measurable (fun ω => Tests.klReplicaError prior
      (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J z
      (fun ω => Oracle.normalizedField score s (z ω)) (fun ω => (sd ω).gauss i) ω) :=
    Tests.measurable_klReplicaError_of_field prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) s (Real.exp (3*h)) P.a P.J
      (Real.one_le_exp (by positivity)) ha z (fun ω => Oracle.normalizedField score s (z ω))
      (fun ω => (sd ω).gauss i) hz hc (measurable_pi_iff.mpr fun j => hG i j)
  have heq : {ω | prefixKLReplicaFailure prior P s h (z ω) η
      (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1}=
      {ω | prefixKLTestReached (run score (dirApproxV3KLPrefixProgram P s h (z ω) (sd ω))).1} ∩
      ⋃i : Fin P.Jcov,{ω | η < |Tests.klReplicaError prior (Oracle.normalizedField score)
        s (Real.exp (3*h)) P.a P.J z (fun ω => Oracle.normalizedField score s (z ω))
        (fun ω => (sd ω).gauss i) ω|} := by
    ext ω
    simpa only [Set.mem_inter_iff,Set.mem_iUnion,Set.mem_ofPred_eq,Tests.klReplicaError] using
      prefixKLReplicaFailure_run_iff prior P s h (z ω) (sd ω) score ha η
  rw [heq]
  apply hreach.inter
  apply MeasurableSet.iUnion
  intro i
  simpa only [Real.norm_eq_abs] using measurableSet_lt measurable_const (herr i).norm

end SqrtDiffusion.Algorithm.Execution
