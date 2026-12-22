import DiffusionLower.CurrentManuscript.InformationTraceMonotonicity

/-! Half the averaged trace is bounded by genuine information, and integrated energy is bounded by final information. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

private theorem information_exponential_trace_integral (T a b : ℝ) :
    (∫v in a..b,exp (2*(v-b))*T)=T/2*(1-exp (2*(a-b))) := by
  have hd (v : ℝ) : HasDerivAt (fun v => T/2*exp (2*(v-b))) (exp (2*(v-b))*T) v := by
    have hh := (((hasDerivAt_id v).sub_const b).const_mul 2).exp.const_mul (T/2)
    convert hh using 1
    · funext x
      simp only [id_eq]
    · simp only [id_eq]
      ring
  have hInt : IntervalIntegrable (fun v => exp (2*(v-b))*T) volume a b :=
    (by fun_prop : Continuous (fun v : ℝ => exp (2*(v-b))*T)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hInt]
  simp only [sub_self,mul_zero,exp_zero,mul_one]
  ring

theorem information_trace_finite_interval_lower (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a≤b) :
    averagedCovarianceTrace μ b/2*(1-exp (2*(a-b)))≤(channelMutualInformation μ b).toReal := by
  have hLow : (∫v in a..b,exp (2*(v-b))*averagedCovarianceTrace μ b)≤
      ∫v in a..b,averagedCovarianceTrace μ v := by
    apply intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous (fun v : ℝ => exp (2*(v-b))*averagedCovarianceTrace μ b)).intervalIntegrable a b)
      ((continuous_averagedCovarianceTrace μ).intervalIntegrable a b)
    intro v hv
    exact information_trace_lower_exponential μ hμ hv.2
  rw [information_exponential_trace_integral,← channel_mutual_information_increment μ hμ a b] at hLow
  have hNonneg : 0≤(channelMutualInformation μ a).toReal := ENNReal.toReal_nonneg
  linarith

theorem information_half_trace_le (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    averagedCovarianceTrace μ u/2≤(channelMutualInformation μ u).toReal := by
  have hBound (n : ℕ) : averagedCovarianceTrace μ u/2*(1-exp (-2*(n:ℝ)))≤
      (channelMutualInformation μ u).toReal := by
    have hh := information_trace_finite_interval_lower μ hμ (a:=u-(n:ℝ))
      (sub_le_self u (Nat.cast_nonneg n))
    simpa only [show 2*((u-(n:ℝ))-u)= -2*(n:ℝ) by ring] using hh
  have hLin : Tendsto (fun n : ℕ => -2*(n:ℝ)) atTop atBot := by
    simpa only [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).2 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hExp : Tendsto (fun n : ℕ => exp (-2*(n:ℝ))) atTop (𝓝 0) := tendsto_exp_atBot.comp hLin
  have hLim : Tendsto (fun n : ℕ => averagedCovarianceTrace μ u/2*(1-exp (-2*(n:ℝ))))
      atTop (𝓝 (averagedCovarianceTrace μ u/2)) := by
    have hC : Tendsto (fun _ : ℕ => averagedCovarianceTrace μ u/2) atTop (𝓝 (averagedCovarianceTrace μ u/2)) := tendsto_const_nhds
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero,mul_one] using hC.mul (hOne.sub hExp)
  exact le_of_tendsto' hLim hBound

theorem integrated_covariance_energy_le_information (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a b : ℝ) :
    (∫u in a..b,averagedCovarianceEnergy μ u)≤(channelMutualInformation μ b).toReal := by
  rw [integral_averagedCovarianceEnergy μ hμ a b,← channel_mutual_information_increment μ hμ a b]
  have ha := information_half_trace_le μ hμ a
  have hb := averagedCovarianceTrace_nonneg μ b
  linarith

end DiffusionLower.CurrentManuscript
