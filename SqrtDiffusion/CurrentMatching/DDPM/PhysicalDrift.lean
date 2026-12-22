import SqrtDiffusion.CurrentMatching.DDPM.BayesDenoiser
import SqrtDiffusion.CurrentMatching.DDPM.PhysicalBrownian
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

/-! The actual DDPM drift along a continuous original path, with a continuous
panel extension derived from strictly positive remaining noise variance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def ddpmDrift (a r : ℝ) (x : E) : E:=
  (ddpmTerminalVariance a-r)⁻¹ • (bayesDenoiser prior (ddpmTerminalVariance a-r) x-x)

theorem continuous_bayesDenoiser_comp (hp : MemLp id 2 prior)
    (t : ℝ → ℝ) (z : ℝ → E) (ht : Continuous t) (hz : Continuous z) (hpos : ∀ r,0<t r) :
    Continuous (fun r => bayesDenoiser prior (t r) (z r)) := by
  have hu : Continuous (fun r => varianceToLogSNR (t r)):=by
    unfold varianceToLogSNR
    exact (ht.log (fun r => (hpos r).ne')).neg.div_const 2
  have hm : Continuous (fun r => posteriorMean prior (varianceToLogSNR (t r))
      (Real.exp (varianceToLogSNR (t r)) • z r)):=
    (continuous_posteriorMean_joint prior hp).comp (hu.prodMk ((Real.continuous_exp.comp hu).smul hz))
  have he : (fun r => bayesDenoiser prior (t r) (z r))=
      fun r => Real.exp (-varianceToLogSNR (t r)) • posteriorMean prior (varianceToLogSNR (t r))
        (Real.exp (varianceToLogSNR (t r)) • z r):=funext (fun r => bayesDenoiser_rescaled prior _ _)
  rw [he]
  exact (Real.continuous_exp.comp hu.neg).smul hm

def ddpmPanelDrift (hab : a≤b) (X : VectorPath 0 (ddpmClock a b) ι) (r : ℝ) : E:=
  ddpmDrift prior a (projIcc 0 (ddpmClock a b) (ddpmClock_nonneg hab) r)
    (forcingExtension (ddpmClock_nonneg hab) X r)

theorem continuous_ddpmPanelDrift (hp : MemLp id 2 prior) (hab : a≤b)
    (X : VectorPath 0 (ddpmClock a b) ι) : Continuous (ddpmPanelDrift prior hab X) := by
  let tau : ℝ → ℝ:=fun r => ddpmTerminalVariance a-(projIcc 0 (ddpmClock a b) (ddpmClock_nonneg hab) r : ℝ)
  have ht : Continuous tau:=continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hpos (r : ℝ) : 0<tau r := by
    have H:=(projIcc 0 (ddpmClock a b) (ddpmClock_nonneg hab) r).property.2
    have hT:=ddpmClock_lt_terminal a b
    dsimp [tau]
    linarith
  have hD:=continuous_bayesDenoiser_comp prior hp tau (forcingExtension (ddpmClock_nonneg hab) X)
    ht (forcingExtension _ X).continuous hpos
  exact (ht.inv₀ (fun r => (hpos r).ne')).smul (hD.sub (forcingExtension _ X).continuous)

theorem ddpmPanelDrift_of_mem (hab : a≤b) (X : VectorPath 0 (ddpmClock a b) ι)
    {r : ℝ} (hr : r∈Icc (0:ℝ) (ddpmClock a b)) :
    ddpmPanelDrift prior hab X r=ddpmDrift prior a r (forcingExtension (ddpmClock_nonneg hab) X r) := by
  unfold ddpmPanelDrift
  rw [projIcc_of_mem _ hr]

theorem ddpm_remainingVariance (a u : ℝ) : ddpmTerminalVariance a-ddpmClock a u=Real.exp (-2*u) := by
  unfold ddpmClock
  ring

theorem ddpmDrift_normalized (u : ℝ) (x : E) :
    (2*Real.exp (-u)) • ddpmDrift prior a (ddpmClock a u) x=
      2 • (posteriorMean prior u (Real.exp u • x)-Real.exp u • x) := by
  rw [ddpmDrift,ddpm_remainingVariance,smul_smul]
  have hcoef : (2*Real.exp (-u))*(Real.exp (-2*u))⁻¹=2*Real.exp u := by
    rw [← Real.exp_neg]
    calc
      _ = 2*(Real.exp (-u)*Real.exp (-(-2*u))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [hcoef,smul_sub]
  have hD : Real.exp u • bayesDenoiser prior (Real.exp (-2*u)) x=posteriorMean prior u (Real.exp u • x) := by
    simpa only [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] using
      normalized_bayesDenoiser prior u (Real.exp u • x)
  rw [mul_smul,mul_smul,hD]
  module

end SqrtDiffusion.CurrentMatching.DDPM
