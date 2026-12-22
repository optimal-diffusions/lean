import SqrtDiffusion.CurrentMatching.Picard.TimeDomain
import SqrtDiffusion.Predictor.NovemberSignedTime

/-! The explicit sector inequality away from the origin-scale cap. -/
noncomputable section
open Set Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal

theorem taper_sector {h γ τ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤1/16)
    (hShort : h+2*γ*(h+τ)≤1/4) {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ)
    (hAway : (1+4*γ)*τ<‖t‖) :
    ‖t‖/15≤(Complex.exp t-1).re-|(Complex.exp t-1).im| := by
  have hNorm := (norm_le_of_mem_centeredPicardTimeDomain hγ ht).trans hShort
  rcases small_or_positive_fluxCoeff_of_taper h γ τ t hγ hγ1 hNorm ht with hs|hSign
  · exact (not_le_of_gt hAway hs).elim
  · by_cases hIm : 0≤(Complex.exp t-1).im
    · have H := hSign (-1) (by norm_num)
      change ‖t‖/15≤(Complex.exp t-1).re+(-1)*(Complex.exp t-1).im at H
      rw [abs_of_nonneg hIm]
      linarith
    · have H := hSign 1 (by norm_num)
      change ‖t‖/15≤(Complex.exp t-1).re+1*(Complex.exp t-1).im at H
      rw [abs_of_nonpos (le_of_not_ge hIm)]
      linarith

end SqrtDiffusion.CurrentMatching.Picard
