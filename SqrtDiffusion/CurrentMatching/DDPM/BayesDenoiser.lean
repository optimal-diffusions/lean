import SqrtDiffusion.Legacy.Channel.PhysicalTweedie

/-! The Bayes denoiser is the actual conditional mean of the physical Gaussian
observation, with its normalized identity and Tweedie formula derived. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def bayesDenoiser (t : ℝ) (x : E) : E:=∫ y,y ∂dataNoisePosterior prior (varianceToLogSNR t) x

theorem bayesDenoiser_rescaled (t : ℝ) (x : E) :
    bayesDenoiser prior t x=Real.exp (-varianceToLogSNR t) •
      posteriorMean prior (varianceToLogSNR t) (Real.exp (varianceToLogSNR t) • x) := by
  rw [posteriorMean_eq_smul_integral,smul_smul,← Real.exp_add]
  simp only [neg_add_cancel,Real.exp_zero,one_smul]
  rfl

theorem normalized_bayesDenoiser (u : ℝ) (z : E) :
    Real.exp u • bayesDenoiser prior (Real.exp (-2*u)) (Real.exp (-u) • z)=posteriorMean prior u z := by
  rw [bayesDenoiser_rescaled,varianceToLogSNR_exp_neg_two_mul]
  simp only [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem bayesDenoiser_tweedie (hp : MemLp id 2 prior) {t : ℝ} (ht : 0<t) (x : E) :
    bayesDenoiser prior t x=x+t • SqrtDiffusion.Channel.physicalScore prior t x := by
  let u:=varianceToLogSNR t
  have hneg : Real.exp (-u)=Real.sqrt t:=exp_neg_varianceToLogSNR ht
  have hcancel : Real.sqrt t*Real.exp u=1 := by
    rw [← hneg,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have H:=posteriorMean_eq_physicalScore prior hp ht (Real.exp u • x)
  change posteriorMean prior u (Real.exp u • x)=_ at H
  rw [smul_smul,hcancel,one_smul] at H
  rw [bayesDenoiser_rescaled]
  change Real.exp (-u) • posteriorMean prior u (Real.exp u • x)=_
  rw [H,smul_add,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,
    smul_smul,hneg,← pow_two,Real.sq_sqrt ht.le]

theorem bayesDenoiser_conditional {t : ℝ} (ht : 0<t) :
    ((prior.prod (stdGaussian E)).map (fun p => p.1+Real.sqrt t • p.2)) ⊗ₘ
      dataNoisePosterior prior (varianceToLogSNR t)=
      (prior.prod (stdGaussian E)).map (fun p => (p.1+Real.sqrt t • p.2,p.1)) :=
  physical_posterior_disintegration prior ht

end SqrtDiffusion.CurrentMatching.DDPM
