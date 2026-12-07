import SqrtDiffusion.Diffusion.ResamplingChannelLaw
import SqrtDiffusion.Channel.CenteredMomentBounds

/-! # Genuine second moments of the actual posterior-resampling fluctuations

The sharp fluctuation bound uses the actual posterior disintegration and the
probability-only averaged covariance trace bound. Signal and mean L2 separately
retain the original prior L2 hypothesis; no fourth moment is used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

private theorem measurable_jointFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    Measurable (fun p : E × E => Channel.posteriorFluctuation prior u p.1 p.2) :=
  (Channel.measurable_posteriorFluctuation prior).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

/-- The joint fluctuation is genuinely L2 even for a heavy-tailed probability prior. -/
theorem memLp_joint_posteriorFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    MemLp (fun p : E × E => Channel.posteriorFluctuation prior u p.1 p.2) 2 (Channel.jointLaw prior u) := by
  have hm := measurable_jointFluctuation prior u
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  rw [←Channel.posterior_disintegration]
  apply (Measure.integrable_compProd_iff (hm.norm.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => (Channel.memLp_posteriorFluctuation prior u z 2).integrable_norm_pow')
  · simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using
      Channel.integrable_posterior_fluctuation_moment prior u 2

theorem integral_joint_posteriorFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    (∫ p : E × E,Channel.posteriorFluctuation prior u p.1 p.2 ∂Channel.jointLaw prior u) = 0 := by
  have hi := (memLp_joint_posteriorFluctuation prior u).integrable (by norm_num)
  rw [←Channel.posterior_disintegration] at hi ⊢
  rw [Measure.integral_compProd hi]
  simp only [Channel.integral_posteriorFluctuation,integral_zero]

theorem integral_joint_posteriorFluctuation_norm_sq
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    (∫ p : E × E,‖Channel.posteriorFluctuation prior u p.1 p.2‖^2 ∂Channel.jointLaw prior u) =
      ∫ z,Channel.operatorTrace (Channel.posteriorCovariance prior u z) ∂Channel.outputLaw prior u := by
  have hi := (memLp_joint_posteriorFluctuation prior u).integrable_norm_pow'
  rw [←Channel.posterior_disintegration] at hi ⊢
  rw [Measure.integral_compProd hi]
  simp only [Channel.integral_posteriorFluctuation_norm_sq]

theorem integral_joint_posteriorFluctuation_norm_sq_le_dimension
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    (∫ p : E × E,‖Channel.posteriorFluctuation prior u p.1 p.2‖^2 ∂Channel.jointLaw prior u) ≤ Fintype.card ι := by
  rw [integral_joint_posteriorFluctuation_norm_sq]
  exact Channel.integral_trace_posteriorCovariance_le_dimension prior u

/-- The original prior second moment, not an assumed posterior-mean bound. -/
theorem memLp_joint_signal (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ)
    (hprior : MemLp id 2 prior) :
    MemLp (fun p : E × E => Real.exp u • p.2) 2 (Channel.jointLaw prior u) := by
  rw [Channel.jointLaw_eq_map]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  exact (hprior.const_smul (Real.exp u)).comp_fst (stdGaussian E)

theorem memLp_joint_posteriorMean (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ)
    (hprior : MemLp id 2 prior) :
    MemLp (fun p : E × E => Channel.posteriorMean prior u p.1) 2 (Channel.jointLaw prior u) := by
  have h := (memLp_joint_signal prior u hprior).sub (memLp_joint_posteriorFluctuation prior u)
  convert h using 1
  funext p
  simp [Channel.posteriorFluctuation]


/-- Current observation/data pair on the one original terminal P_N carrier. -/
def resamplingTerminalPair (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n))
    (h : RecordedHistory (E × VectorPath a b ι) E (2^n)) : E × E :=
  resamplingCurrentPair eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) j.val j.isLt.le
    (frestrictLe₂ (show j.val+1≤2^n by have := j.isLt; omega) h)

theorem measurable_resamplingTerminalPair (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n)) :
    Measurable (resamplingTerminalPair (ι := ι) eta hab n j) :=
  (measurable_resamplingCurrentPair _ _ _ _ _).comp (measurable_frestrictLe₂ _)

theorem resamplingTerminalPair_law (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n)) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map (resamplingTerminalPair eta hab.le n j) =
      Channel.jointLaw prior (dyadicMeshPoint a b n j.val) :=
  dyadicResamplingCurrentPair_law_terminal prior eta heta hab n j.val j.isLt

def resamplingFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n))
    (h : RecordedHistory (E × VectorPath a b ι) E (2^n)) : E :=
  Channel.posteriorFluctuation prior (dyadicMeshPoint a b n j.val)
    (resamplingTerminalPair eta hab n j h).1 (resamplingTerminalPair eta hab n j h).2

theorem measurable_resamplingFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n)) :
    Measurable (resamplingFluctuation prior eta hab n j) :=
  (measurable_jointFluctuation prior _).comp (measurable_resamplingTerminalPair eta hab n j)

theorem memLp_resamplingFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n)) :
    MemLp (resamplingFluctuation prior eta hab.le n j) 2
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  (memLp_joint_posteriorFluctuation prior _).comp_measurePreserving
    ⟨measurable_resamplingTerminalPair eta hab.le n j,resamplingTerminalPair_law prior eta heta hab n j⟩

theorem memLp_resamplingSignal (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n))
    (hprior : MemLp id 2 prior) :
    MemLp (fun h => Real.exp (dyadicMeshPoint a b n j.val) • (resamplingTerminalPair eta hab.le n j h).2) 2
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  (memLp_joint_signal prior _ hprior).comp_measurePreserving
    ⟨measurable_resamplingTerminalPair eta hab.le n j,resamplingTerminalPair_law prior eta heta hab n j⟩

theorem memLp_resamplingMean (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n))
    (hprior : MemLp id 2 prior) :
    MemLp (fun h => Channel.posteriorMean prior (dyadicMeshPoint a b n j.val)
      (resamplingTerminalPair eta hab.le n j h).1) 2
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  (memLp_joint_posteriorMean prior _ hprior).comp_measurePreserving
    ⟨measurable_resamplingTerminalPair eta hab.le n j,resamplingTerminalPair_law prior eta heta hab n j⟩

theorem integral_resamplingFluctuation (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n)) :
    (∫ h,resamplingFluctuation prior eta hab.le n j h
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) = 0 := by
  change (∫ h,(fun p : E × E => Channel.posteriorFluctuation prior (dyadicMeshPoint a b n j.val) p.1 p.2)
    (resamplingTerminalPair eta hab.le n j h) ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))=0
  rw [←integral_map (measurable_resamplingTerminalPair eta hab.le n j).aemeasurable
    (measurable_jointFluctuation prior _).aestronglyMeasurable,
    resamplingTerminalPair_law prior eta heta hab n j,integral_joint_posteriorFluctuation]

theorem integral_resamplingFluctuation_norm_sq_le_dimension
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n)) :
    (∫ h,‖resamplingFluctuation prior eta hab.le n j h‖^2
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) ≤ Fintype.card ι := by
  change (∫ h,(fun p : E × E => ‖Channel.posteriorFluctuation prior (dyadicMeshPoint a b n j.val) p.1 p.2‖^2)
    (resamplingTerminalPair eta hab.le n j h) ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤_
  rw [←integral_map (measurable_resamplingTerminalPair eta hab.le n j).aemeasurable
    ((measurable_jointFluctuation prior _).norm.pow_const 2).aestronglyMeasurable,
    resamplingTerminalPair_law prior eta heta hab n j]
  exact integral_joint_posteriorFluctuation_norm_sq_le_dimension prior _

end SqrtDiffusion.Diffusion
