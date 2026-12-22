import DiffusionLower.CurrentManuscript.InformationCapacity
import DiffusionLower.CurrentManuscript.InformationEnergyComparison
import SqrtDiffusion.Channel.IntrinsicEnergy

/-! The genuine information bound at the source horizon uses only covering dimension and the initial second moment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 550000

theorem channel_information_intrinsic_increment_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b δ D : ℝ} (hδ : 0<δ) (hab : a≤b) (hb : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) :
    (channelMutualInformation μ b).toReal-(channelMutualInformation μ a).toReal≤512*D*(b-a) := by
  rw [channel_mutual_information_increment μ hμ a b]
  have hh : (∫u in a..b,averagedCovarianceTrace μ u)≤∫_ : ℝ in a..b,512*D :=
    intervalIntegral.integral_mono_on hab
    ((continuous_averagedCovarianceTrace μ).intervalIntegrable a b)
    (intervalIntegrable_const (c:=512*D))
    (fun u hu => (averagedCovarianceTrace_le_intrinsic μ hδ (hu.2.trans hb)).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num)))
  rw [intervalIntegral.integral_const] at hh
  simpa only [smul_eq_mul,mul_comm] using hh

theorem channel_initial_information_le_one (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {T₀ : ℝ} (hT : 0<T₀) (hMoment : (∫x,‖x‖^2 ∂μ)≤T₀) :
    (channelMutualInformation μ (-log T₀/2)).toReal≤1 := by
  have hh := channel_information_capacity_bound μ hμ (-log T₀/2)
  have hExp : (exp (-log T₀/2))^2=T₀⁻¹ := by
    rw [← exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(-log T₀/2)= -log T₀ by ring,exp_neg,exp_log hT]
  rw [hExp] at hh
  have hB : T₀⁻¹*(∫x,‖x‖^2 ∂μ)≤1 := by
    rw [← div_eq_inv_mul]
    exact (div_le_one hT).2 hMoment
  exact hh.trans hB

theorem channel_information_horizon_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {T₀ b δ D : ℝ} (hT : 0<T₀) (hMoment : (∫x,‖x‖^2 ∂μ)≤T₀)
    (hδ : 0<δ) (hab : -log T₀/2≤b) (hb : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) :
    (channelMutualInformation μ b).toReal≤1+512*D*(b-(-log T₀/2)) := by
  have hh := channel_information_intrinsic_increment_bound μ hμ hδ hab hb hD
  have hi := channel_initial_information_le_one μ hμ hT hMoment
  linarith

theorem integrated_covariance_energy_horizon_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {T₀ b δ D : ℝ} (hT : 0<T₀) (hMoment : (∫x,‖x‖^2 ∂μ)≤T₀)
    (hδ : 0<δ) (hab : -log T₀/2≤b) (hb : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) :
    (∫u in (-log T₀/2)..b,averagedCovarianceEnergy μ u)≤1+512*D*(b-(-log T₀/2)) :=
  (integrated_covariance_energy_le_information μ hμ _ _).trans
    (channel_information_horizon_bound μ hμ hT hMoment hδ hab hb hD)

end DiffusionLower.CurrentManuscript
