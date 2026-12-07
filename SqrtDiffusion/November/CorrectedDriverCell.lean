import SqrtDiffusion.Channel.PosteriorTime
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

set_option warningAsError true
open MeasureTheory Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def channelScore (u : ℝ) (z : E) : E := posteriorMean π₀ u z - z

def backwardDrift (η u : ℝ) (z : E) : E :=
  -(posteriorMean π₀ u z) + η • channelScore π₀ u z

theorem forward_drift_score (η u : ℝ) (z : E) :
    reverseDrift π₀ η u z = posteriorMean π₀ u z + η • channelScore π₀ u z := by
  unfold reverseDrift channelScore;module

theorem backward_drift_score (η u : ℝ) (z : E) :
    backwardDrift π₀ η u z = (-η) • z - (1-η) • posteriorMean π₀ u z := by
  unfold backwardDrift channelScore;module

/-- Positive forward-to-backward ratio for the two Euler cells and their
endpoint channel densities. Gaussian normalizing constants cancel. -/
def cellRatio (η u h : ℝ) (x y : E) : ℝ :=
  outputDensity π₀ u x * exp (-‖(y-x) - h • reverseDrift π₀ η u x‖^2/(4*η*h)) /
  (outputDensity π₀ (u+h) y * exp (-‖(x-y) - h • backwardDrift π₀ η (u+h) y‖^2/(4*η*h)))

private theorem gaussian_exponents {η h : ℝ} (hη : 0<η) (hh : 0<h) (d F B : E) :
    -‖d - h • F‖^2/(4*η*h) + ‖-d - h • B‖^2/(4*η*h) =
      ⟪d,F+B⟫_ℝ/(2*η) + h*(‖B‖^2-‖F‖^2)/(4*η) := by
  simp only [norm_sub_sq_real,norm_neg,inner_neg_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,inner_add_right]
  field_simp;ring

private theorem norm_drift_diff {η : ℝ} (hη : 0<η) (u : ℝ) (x : E) :
    (‖backwardDrift π₀ η u x‖^2-‖reverseDrift π₀ η u x‖^2)/(4*η) =
      -⟪channelScore π₀ u x,posteriorMean π₀ u x⟫_ℝ := by
  rw [forward_drift_score,backwardDrift]
  simp only [norm_add_sq_real,norm_neg,inner_neg_left,real_inner_smul_right,
    real_inner_comm (posteriorMean π₀ u x) (channelScore π₀ u x)]
  field_simp; ring

/-- The actual log ratio has a centered quadratic leading part. Only a
trapezoidal log-density defect, the covariance Taylor defect of the posterior
mean, and a backward drift-norm increment are left. -/
theorem cell_log_ratio_decomposition (h₂ : MemLp id 2 π₀) {η h : ℝ} (hη : 0<η) (hh : 0<h)
    (u : ℝ) (x y : E) :
    let d := y-x
    let C := posteriorCovariance π₀ u x
    let ell := fun v z => log (normalizer π₀ v z)
    let timeSlope := deriv (fun v => ell v x) u
    let densityDefect := ell (u+h) y - ell u x -
      (⟪d,channelScore π₀ u x+channelScore π₀ (u+h) y⟫_ℝ/2 + h*timeSlope)
    let meanDefect := posteriorMean π₀ (u+h) y - posteriorMean π₀ u x - C d
    log (cellRatio π₀ η u h x y) =
      h*operatorTrace C - ⟪d,C d⟫_ℝ/(2*η) - densityDefect -
      ⟪d,meanDefect⟫_ℝ/(2*η) +
      h*(‖backwardDrift π₀ η (u+h) y‖^2-‖backwardDrift π₀ η u x‖^2)/(4*η) := by
  intro d C ell timeSlope densityDefect meanDefect
  let F := reverseDrift π₀ η u x
  let B := backwardDrift π₀ η (u+h) y
  have time : timeSlope = -⟪channelScore π₀ u x,posteriorMean π₀ u x⟫_ℝ-operatorTrace C := by
    dsimp only [timeSlope,ell,C,channelScore]
    rw [(hasDerivAt_log_normalizer_time π₀ h₂ u x).deriv,
      show x-posteriorMean π₀ u x = -(posteriorMean π₀ u x-x) by abel,inner_neg_left]
  have D (v : ℝ) (z : E) : log (outputDensity π₀ v z)=log (gaussianConstant ι)+ell v z :=
    log_mul (gaussianConstant_pos (ι:=ι)).ne' (normalizer_pos π₀ v z).ne'
  have raw : log (cellRatio π₀ η u h x y) = ell u x - ell (u+h) y +
      ⟪d,F+B⟫_ℝ/(2*η) + h*(‖B‖^2-‖F‖^2)/(4*η) := by
    unfold cellRatio
    rw [log_div (mul_pos (outputDensity_pos ..) (exp_pos _)).ne'
      (mul_pos (outputDensity_pos ..) (exp_pos _)).ne',
      log_mul (outputDensity_pos ..).ne' (exp_pos _).ne',
      log_mul (outputDensity_pos ..).ne' (exp_pos _).ne',log_exp,log_exp,D,D]
    rw [show x-y = -d by dsimp [d];abel]
    have cell := gaussian_exponents hη hh d F B
    dsimp only [d,F,B] at *
    linear_combination cell
  have split : F+B = η • (channelScore π₀ u x + channelScore π₀ (u+h) y) -
       (posteriorMean π₀ (u+h) y-posteriorMean π₀ u x) := by
    dsimp only [F,B];rw [forward_drift_score,backwardDrift];module
  rw [raw,split]
  dsimp only [densityDefect,meanDefect]
  rw [time]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
  have norm := norm_drift_diff π₀ hη u x
  change (‖backwardDrift π₀ η u x‖^2-‖F‖^2)/(4*η)=_ at norm
  change _ = _ + h*(‖B‖^2-‖backwardDrift π₀ η u x‖^2)/(4*η)
  field_simp at norm
  have nF : ‖F‖^2=‖backwardDrift π₀ η u x‖^2+4*η*⟪channelScore π₀ u x,posteriorMean π₀ u x⟫_ℝ := by linarith only [norm]
  rw [nF];field_simp;ring

end SqrtDiffusion.November.CorrectedDriver
