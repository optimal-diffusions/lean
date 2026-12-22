import SqrtDiffusion.CurrentUpper.SourceAuxiliaryDrift
import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift

/-! The auxiliary reverse-drift perturbation costs only the original
unclipped score error. The lower-integral form includes infinite energies. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Corrector.November
open scoped ENNReal
variable {L : Type*} {d : ℕ} {h : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin d)

omit h in
theorem sourceAuxiliaryDrift_difference_bound (prior : Measure X) [IsProbabilityMeasure prior]
    {eta R : ℝ} (heta : 0≤eta) (hR : 0≤R) (s : ℝ)
    (force : L → ℝ → X) (score : ℝ → X → X) (l : L) (t : ℝ) (y : X) :
    ‖reverseDrift prior eta (s+t) y-sourceAuxiliaryDrift prior s eta R force score l t y‖≤
      (1+eta)*‖SqrtDiffusion.Oracle.normalizedField score (s+t) y-Channel.posteriorMean prior (s+t) y‖:=by
  have he : reverseDrift prior eta (s+t) y-sourceAuxiliaryDrift prior s eta R force score l t y=
      -clippingExtraDrift R
        (scoreResidual eta (force l) (fun t z => Channel.posteriorMean prior (s+t) z))
        (scoreResidual eta (force l) (fun t z => SqrtDiffusion.Oracle.normalizedField score (s+t) z)) t y:=by
    unfold sourceAuxiliaryDrift
    abel
  rw [he,norm_neg]
  have hc:=norm_radialClip_sub_le hR
    (scoreResidual eta (force l) (fun t z => SqrtDiffusion.Oracle.normalizedField score (s+t) z) t y)
    (scoreResidual eta (force l) (fun t z => Channel.posteriorMean prior (s+t) z) t y)
  change ‖clippingExtraDrift R _ _ t y‖≤_ at hc
  apply hc.trans
  have hd : scoreResidual eta (force l) (fun t z => SqrtDiffusion.Oracle.normalizedField score (s+t) z) t y-
      scoreResidual eta (force l) (fun t z => Channel.posteriorMean prior (s+t) z) t y=
      (1+eta) • (SqrtDiffusion.Oracle.normalizedField score (s+t) y-Channel.posteriorMean prior (s+t) y):=by
    unfold scoreResidual
    module
  rw [hd,norm_smul,Real.norm_of_nonneg (by linarith)]

theorem sourceAuxiliaryDrift_energy_le (prior : Measure X) [IsProbabilityMeasure prior]
    {eta R : ℝ} (heta : 0≤eta) (hR : 0≤R) (s : ℝ)
    (force : L → ℝ → X) (score : ℝ → X → X) (l : L) (w : VectorPath 0 h (Fin d)) :
    pathDriftEnergy (fun t y => reverseDrift prior eta (s+t) y)
      (sourceAuxiliaryDrift prior s eta R force score l) w≤
      ENNReal.ofReal ((1+eta)^2)*pathDriftEnergy
        (fun t y => SqrtDiffusion.Oracle.normalizedField score (s+t) y)
        (fun t y => Channel.posteriorMean prior (s+t) y) w:=by
  unfold pathDriftEnergy
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [intervalZero,ht,dite_true]
  rw [←ENNReal.ofReal_mul (sq_nonneg (1+eta)),←mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (sourceAuxiliaryDrift_difference_bound prior heta hR s force score l t _) 2)

end SqrtDiffusion.CurrentUpper
