import DiffusionLower.Backup.GaussianExponentialIntegrability
import DiffusionLower.Backup.IdealAuxiliary

/-!
# Qualitative finiteness of the actual proposal-to-reverse RN square

F3 of the independently reviewed and released ideal finiteness contract.
Every constant used below is qualitative and may depend on the prior/state;
none enters an accuracy budget. No global integrability is inferred here.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

/-- The actual proposal variance is strictly smaller than the current physical variance. -/
theorem reverseVariance_lt_time {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    reverseVariance t delta < t := by
  unfold reverseVariance
  apply (div_lt_iff₀ (add_pos ht hd)).mpr
  nlinarith [sq_pos_of_pos ht]

/-- The sharp actual potential growth gives exponential absolute integrability. -/
theorem idealPotential_exp_abs_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    Integrable (fun x => Real.exp (|idealPotential π t delta y x|))
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) := by
  obtain ⟨C,_hC,hbound⟩ := idealPotential_growth π ht y
  have hgate : 2*(1/(2*t))*reverseVariance t delta < 1 := by
    rw [show 2*(1/(2*t))*reverseVariance t delta=reverseVariance t delta/t by ring]
    exact (div_lt_one ht).mpr (reverseVariance_lt_time ht hd)
  have hi := integrable_arcGaussian_exp_quadratic_norm
    (idealCenter π t delta y) (reverseVariance_pos ht hd) hgate
    (‖Dense.PhysicalChannel.posteriorMean π (t+delta) y‖/t) C
  apply hi.mono' (by
    have hm := (measurable_idealPotential π t delta y).norm
    simpa only [Real.norm_eq_abs] using hm.exp.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  convert hbound x using 1
  ring

/-- The actual Gaussian proposal has finite RN square against the literal reverse row. -/
theorem idealProposal_reverse_rnSquare_finite (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    Integrable (fun x => ((arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).rnDeriv
      (reverseKernel π t delta y) x).toReal^2) (reverseKernel π t delta y) ∧
      rnSquare (arcGaussian (idealCenter π t delta y) (reverseVariance t delta))
        (reverseKernel π t delta y) ≠ ∞ := by
  have habs := idealPotential_exp_abs_integrable π ht hd y
  have hn : Integrable (fun x => Real.exp (-idealPotential π t delta y x))
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) := by
    apply habs.mono' (measurable_idealPotential π t delta y).neg.exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have hRN := rnSquare_base_tilt_finite
    (arcGaussian (idealCenter π t delta y) (reverseVariance t delta))
    (measurable_idealPotential π t delta y)
    (idealPotential_exp_integrable π hπ ht hd y) hn
  rw [← reverseKernel_eq_ideal_tilt π hπ ht hd y] at hRN
  exact hRN

end DiffusionLower.Backup
