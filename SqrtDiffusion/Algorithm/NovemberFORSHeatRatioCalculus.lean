import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSProgram
import SqrtDiffusion.Algorithm.NovemberFORSPosteriorIncrementMGF
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Raw conditional heat density over its exact-score Gaussian proposal.
The logarithmic normalizers do not enter the force used in each mark. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def heatDenoiser (prior : Measure V) [IsFiniteMeasure prior] (u : ℝ) (x : V) : V :=
  x+Oracle.noiseVariance u • Oracle.physicalScore prior u x

def heatDelta (v u : ℝ) : ℝ := Oracle.noiseVariance v-Oracle.noiseVariance u

def idealProposalCenter (prior : Measure V) [IsFiniteMeasure prior] (v u : ℝ) (y : V) : V :=
  y+heatDelta v u • Oracle.physicalScore prior v y

def unnormalizedHeatLogRatio (prior : Measure V) [IsFiniteMeasure prior]
    (v u : ℝ) (y x : V) : ℝ :=
  Real.log (Oracle.physicalOutputDensity prior u x)
    - (2*heatDelta v u)⁻¹*‖x-y‖^2
    + (2*pairVariance v u)⁻¹*‖x-idealProposalCenter prior v u y‖^2

theorem proposal_denoiser_force_identity (v u : ℝ) (hu : v < u) (x y raw : V) :
    (pairVariance v u)⁻¹ • (x-(y+heatDelta v u • raw)) -
      (heatDelta v u)⁻¹ • (x-y) =
    (Oracle.noiseVariance u)⁻¹ • (x-(y+Oracle.noiseVariance v • raw)) := by
  let t := Oracle.noiseVariance u
  let T := Oracle.noiseVariance v
  let Δ := heatDelta v u
  have ht : 0 < t := by exact Real.exp_pos _
  have hT : 0 < T := by exact Real.exp_pos _
  have hd : 0 < Δ := by
    dsimp only [Δ,heatDelta,Oracle.noiseVariance,T,t]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hu]))
  have hTd : Δ+t=T := by dsimp only [Δ,heatDelta,T,t]; ring
  have hτ : pairVariance v u = Δ*t/T := by
    change Δ*t/(Δ+t) = _
    rw [hTd]
  rw [hτ]
  have hσ : (Δ*t/T)⁻¹ = Δ⁻¹+t⁻¹ := by
    field_simp [ht.ne',hT.ne',hd.ne']
    linarith only [hTd]
  have hcoef : (Δ⁻¹+t⁻¹)*Δ = t⁻¹*T := by
    field_simp [ht.ne',hd.ne']
    linarith only [hTd]
  change (Δ*t/T)⁻¹ • (x-(y+Δ • raw))-Δ⁻¹ • (x-y) = t⁻¹ • (x-(y+T • raw))
  rw [hσ,sub_add_eq_sub_sub,sub_add_eq_sub_sub,smul_sub,smul_smul,hcoef,add_smul]
  simp only [smul_sub,smul_smul]
  abel

theorem hasFDerivAt_unnormalizedHeatLogRatio (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : MemLp id 2 prior) (v u : ℝ) (hu : v < u) (y x : V) :
    HasFDerivAt (unnormalizedHeatLogRatio prior v u y)
      ((Oracle.noiseVariance u)⁻¹ • innerSL ℝ (heatDenoiser prior u x-heatDenoiser prior v y)) x := by
  let τ := pairVariance v u
  let Δ := heatDelta v u
  let g := idealProposalCenter prior v u y
  let t := Oracle.noiseVariance u
  have hu0 : 0 < t := Real.exp_pos _
  have hv0 : 0 < Oracle.noiseVariance v := Real.exp_pos _
  have hd : 0 < Δ := by
    dsimp only [Δ,heatDelta,Oracle.noiseVariance]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hu]))
  have hτ : 0 < τ := by
    change 0 < Δ*t/(Δ+t)
    positivity
  have hlog := Oracle.hasFDerivAt_log_physicalOutputDensity prior hm u x
  have h1 := (hasFDerivAt_sub_const (x := x) (𝕜 := ℝ) y).norm_sq.const_mul ((2*Δ)⁻¹)
  have h2 := (hasFDerivAt_sub_const (x := x) (𝕜 := ℝ) g).norm_sq.const_mul ((2*τ)⁻¹)
  have he1 : (2*Δ)⁻¹*2 = Δ⁻¹ := by field_simp [hd.ne']
  have he2 : (2*τ)⁻¹*2 = τ⁻¹ := by field_simp [hτ.ne']
  have hp := proposal_denoiser_force_identity v u hu x y (Oracle.physicalScore prior v y)
  have he : Oracle.physicalScore prior u x + (τ⁻¹ • (x-g) - Δ⁻¹ • (x-y)) =
      t⁻¹ • (heatDenoiser prior u x-heatDenoiser prior v y) := by
    change Oracle.physicalScore prior u x + (τ⁻¹ • (x-g) - Δ⁻¹ • (x-y)) =
      t⁻¹ • ((x+t • Oracle.physicalScore prior u x)-
        (y+Oracle.noiseVariance v • Oracle.physicalScore prior v y))
    have hp' : τ⁻¹ • (x-g) - Δ⁻¹ • (x-y) = t⁻¹ •
         (x-(y+Oracle.noiseVariance v • Oracle.physicalScore prior v y)) := hp
    rw [hp']
    simp only [smul_sub,smul_add,smul_smul,inv_mul_cancel₀ hu0.ne',one_smul]
    abel
  have hCLM :
      innerSL ℝ (Oracle.physicalScore prior u x) -
        (2*Δ)⁻¹ • (2:ℕ) • (innerSL ℝ (x-y)).comp (ContinuousLinearMap.id ℝ V) +
        (2*τ)⁻¹ • (2:ℕ) • (innerSL ℝ (x-g)).comp (ContinuousLinearMap.id ℝ V) =
      t⁻¹ • innerSL ℝ (heatDenoiser prior u x-heatDenoiser prior v y) := by
    ext w
    simp only [two_nsmul,add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_eq_mul]
    simp only [←two_mul,←mul_assoc,he1,he2]
    rw [←real_inner_smul_left,←real_inner_smul_left,←real_inner_smul_left]
    simp only [←inner_sub_left,←inner_add_left]
    rw [←he]
    congr 1
    abel
  have H := (hlog.sub h1).add h2
  exact hCLM ▸ H

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
