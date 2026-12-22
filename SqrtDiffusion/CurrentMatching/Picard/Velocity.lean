import SqrtDiffusion.CurrentMatching.Picard.VelocityCaps

/-! Choose the amplification once after cA, before the prior, dimension,
starting point or thresholds. The cutoff remainder is absorbed by this choice. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

def velocityAmplification (cA : ℝ) (hcA : 0<cA) : ℝ :=
  (exists_moment_coefficient (div_pos hcA (by norm_num : (0:ℝ)<4))
    (by norm_num : (0:ℝ)<128) (by norm_num : (0:ℝ)≤1)).choose

theorem velocityAmplification_pos {cA : ℝ} (hcA : 0<cA) : 0<velocityAmplification cA hcA :=
  (exists_moment_coefficient (div_pos hcA (by norm_num : (0:ℝ)<4))
    (by norm_num : (0:ℝ)<128) (by norm_num : (0:ℝ)≤1)).choose_spec.1

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem complex_velocity (s : ℝ) {D L h γ τ₀ κ cA : ℝ}
    (hD : 1≤D) (hL : 1≤L) (hLD : L≤8*D) (hcA : 0<cA) (hcA1 : cA≤1)
    (hh : 0≤h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4) (hτ : 0≤τ₀) (hτh : τ₀≤h)
    (hκ : 1≤κ) (hLog : log (2+D)≤κ)
    (hTime : (velocityAmplification cA hcA*κ)*h≤1/(512*(exp 1+(exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D 128 L)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀)
    {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤h*(cA*sqrt L))
    (hK : centeredPotential prior s z (t,Δ) (velocityAmplification cA hcA*κ)≤κ) :
    let μ := SqrtDiffusion.Channel.posterior prior s z
    let U := SqrtDiffusion.Channel.posteriorFluctuation prior s z
    let ρ := normalizedDensity μ (fun x => Complex.exp (centeredLikelihood prior s z (t,Δ) x))
    centeredPartition prior s z (t,Δ)≠0 ∧
      ‖centeredVelocity prior s z (t,Δ)‖≤cA*sqrt L/4 ∧
      MemLp ρ 2 μ ∧ (∫ x, ‖ρ x‖ ∂μ)≤complexVelocityConstant ∧
      sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖ρ x‖) U))+
        complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ))≤complexVelocityConstant*L := by
  have H := (exists_moment_coefficient (div_pos hcA (by norm_num : (0:ℝ)<4))
    (by norm_num : (0:ℝ)<128) (by norm_num : (0:ℝ)≤1)).choose_spec.2 hκ (by simpa only [one_mul] using hLog)
  change 4≤velocityAmplification cA hcA*κ ∧ _ at H
  have hL0 : 0≤L := by linarith
  have hRadius : cA*sqrt L≤sqrt (512*D) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt hL0,sq_sqrt (by positivity : 0≤512*D)]
    have hCa2 : cA^2≤1 := by nlinarith
    have H1 := mul_le_mul_of_nonneg_right hCa2 hL0
    nlinarith
  exact complex_velocity_caps prior s hD hL hcA.le hh hh1 hγ hγ1 hτ hτh H.1 (by linarith)
    hRadius hTime H.2.2.1 H.2.2.2 H.2.1 hz ht hΔ hK

end SqrtDiffusion.CurrentMatching.Picard
