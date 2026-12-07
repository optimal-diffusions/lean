import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatRowKL
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferGaussianGrowth

/-! Unconditional local numerical accuracy for the true-score heat row
in the manuscript. Qualitative integrability of the true factor under
the Gaussian proposal is seeded by posterior linear growth; the constants
from that growth never enter the rate. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem source_gaussian_seed_small {v u ds s : ℝ} (hvu : v<u) (hd : 1≤ds) (hs : 1≤s)
    (hmesh : sourceNumericalMesh*(ds*s+s^2)*heatDelta v u ≤ Oracle.noiseVariance u) :
    let C := sourceFieldCoef (pairVariance v u) (Oracle.noiseVariance u)⁻¹ (16+2*s)
    72*C*pairVariance v u < 1/2 := by
  intro C
  let ell := 16+2*s
  let T := Oracle.noiseVariance v
  let t := Oracle.noiseVariance u
  let Δ := heatDelta v u
  let r := Δ/t
  let τ := pairVariance v u
  have ht : 0<t := Real.exp_pos _
  have hT : 0<T := Real.exp_pos _
  have hΔ : 0<Δ := heatDelta_pos_of_clock hvu
  have hτ : 0<τ := heatPairVariance_pos hvu
  have hC : 0≤C := by dsimp only [C,sourceFieldCoef]; positivity
  have hDT : Δ+t=T := by dsimp only [Δ,t,T,heatDelta]; ring
  have hpair : τ = Δ*t/T := by change Δ*t/(Δ+t)=_; rw [hDT]
  have hτT : τ≤T := by
    rw [hpair,div_le_iff₀ hT]
    exact mul_le_mul (by linarith) (by linarith) ht.le hT.le
  have hr : 0≤r := div_nonneg hΔ.le ht.le
  have hr' : 4096*(1+(2000:ℝ))*(ds*s+s^2)*r≤1 := by
    change 4096*(1+(2000:ℝ))*(ds*s+s^2)*(heatDelta v u/t)≤1
    rw [←mul_div_assoc,div_le_one ht]; exact hmesh
  have hsmall := (CCDR.clip_bootstrap_calibration (C:=2000) (by norm_num) hr hd hs hr').2.1
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hγ : 4*(8*Real.pi^2/27)≤20 := by nlinarith only [hπ]
  have heq : C*T=4*(8*Real.pi^2/27)*r*ell^2 := source_pairVariance_time v u ell hvu
  have hCT := heq.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hr) (sq_nonneg _))
  have hτb := mul_le_mul_of_nonneg_left hτT hC
  change 72*C*τ<1/2
  change 12*2000*r*ell^2≤1 at hsmall
  nlinarith only [hCT,hτb,hsmall,mul_nonneg hr (sq_nonneg ell)]

/-- CCDR F.3 on the literal unbounded exact-score kernel. No external
KL, chi-square, Gaussian domination, path-identity, or integrability
hypothesis is assumed. Finite second moment is the only prior regularity. -/
theorem heatRowKL_exact_numerical (π : Measure V) [IsProbabilityMeasure π]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D)
    {v u δ ds s : ℝ} (hvu : v<u) (hδ : 0<δ) (hv : v≤ -Real.log δ/2)
    (hd : 1≤ds) (hds : Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds)
    (hs : 1≤s)
    (hmesh : sourceNumericalMesh*(ds*s+s^2)*heatDelta v u ≤ Oracle.noiseVariance u) :
    heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  rw [heatRowKL_eq_condKernel_optimal π hvu]
  apply physicalHeat_F3_accuracy_of_Bayes_seed π hvu hδ hv hd hds hs hmesh
  · filter_upwards [heatBridge_condKernel_eq_tilted_proposal π hvu] with y hy
    exact hy.trans (truePathMark_tilted π hD hm hvu y _ (heatPairVariance_pos hvu).le).symm
  · apply Filter.Eventually.of_forall
    intro y
    right
    apply gaussian_integrable_exp_heatDenoiser_diff_sq π hD hm u v y _ (heatPairVariance_pos hvu).le
    · have ht : 0≤pairVariance v u := (heatPairVariance_pos hvu).le
      unfold sourceFieldCoef
      positivity
    · exact source_gaussian_seed_small hvu hd hs hmesh

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
