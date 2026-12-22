import SqrtDiffusion.CurrentUpper.DriftCalibration
import SqrtDiffusion.Probability.EntropyDistance

/-! Exact source clipping constants follow from the already chosen drift
reserve; no further physical calibration is required. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

theorem log_two_ge_half : (1/2:ℝ)≤Real.log 2 := by
  have H:=Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have H' : Real.exp (1/2:ℝ)≤2:=by norm_num at H ⊢; exact H
  exact (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr H'

theorem source_clipping_energy {ca amp σ cSigma eta h : ℝ}
    (hamp : 0<amp) (hσ : 0<σ) (heta : 0<eta) (hh : 0<h)
    (hσc : σ≤cSigma) (hreserve : cSigma≤sourceDriftReserve ca amp) :
    let R:=(256:ℝ)*Real.sqrt (eta*(4*σ/h))
    0<R ∧ h*R^2/eta≤1 ∧ h*R^2/(2*eta)≤Real.log 2 := by
  intro R
  let Ccov:=regularTubeConstant (sourceRegularityCoefficient amp)
  let B:=sourceProbabilityShiftCoefficient amp
  have hCov0 : 0≤sourceCovarianceCoefficient:=by
    norm_num [sourceCovarianceCoefficient,SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins.velCoeff]
  have hCreg : 16≤sourceRegularityCoefficient amp:=by
    have H:=(sourceRegularityCoefficient_bounds hamp).2.1
    linarith only [H,hamp,hCov0]
  have hCcov : 256≤Ccov:=by
    have H : 16*sourceRegularityCoefficient amp≤Ccov:=le_max_right _ _
    linarith only [H,hCreg]
  have hE:=posteriorShiftErrorConstant_pos (C:=sourceProbabilityMomentConstant amp) regularTube_constants_pos.2.1
  have hB : 256≤B := by
    have H:=mul_nonneg hE.le (by linarith only [hCcov] : 0≤Ccov)
    dsimp only [B,sourceProbabilityShiftCoefficient,Ccov] at *
    nlinarith only [H,hCcov]
  have hB0 : 0<B:=by linarith only [hB]
  have hbudget : σ*(16*B^2)≤1:=by
    have H:=hσc.trans (hreserve.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (le_div_iff₀ (show 0<16*B^2 by positivity)).mp H
  have hsq : (256:ℝ)^2≤B^2:=pow_le_pow_left₀ (by norm_num) hB 2
  have hsmall:=mul_le_mul_of_nonneg_left hsq (show 0≤16*σ by positivity)
  have hratio : h*R^2/eta=4*(256:ℝ)^2*σ := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hratio2 : h*R^2/(2*eta)=2*(256:ℝ)^2*σ := by
    have H : h*R^2/(2*eta)=(h*R^2/eta)/2:=by ring
    rw [H,hratio]
    ring
  refine ⟨by dsimp only [R]; positivity,?_,?_⟩
  · rw [hratio]
    nlinarith only [hbudget,hsmall]
  · rw [hratio2]
    apply le_trans (b:=1/2) _ log_two_ge_half
    nlinarith only [hbudget,hsmall]

theorem clipping_KL_scalar {h R eta p E : ℝ} (hh : 0≤h) (heta : 0<eta)
    (hE : E≤h^2*R^4*(16:ℝ)^(-p)) :
    (1/(4*eta))*Real.sqrt (2*E)≤(h*R^2/eta)*(4:ℝ)^(-p) := by
  let A:=h*R^2*(4:ℝ)^(-p)
  have hA : 0≤A:=by dsimp [A]; positivity
  have hp : ((4:ℝ)^(-p))^2=(16:ℝ)^(-p) := by
    rw [show (16:ℝ)=4*4 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),pow_two]
  have hAsq : A^2=h^2*R^4*(16:ℝ)^(-p):=by dsimp [A]; rw [mul_pow,mul_pow,hp]; ring
  have hroot : Real.sqrt (2*E)≤4*A := by
    by_cases he : 0≤E
    · have H:=Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) he)
      nlinarith only [H,hE,hAsq,sq_nonneg A,Real.sqrt_nonneg (2*E),hA]
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith only [he])]
      positivity
  have H:=mul_le_mul_of_nonneg_left hroot (show 0≤1/(4*eta) by positivity)
  refine H.trans_eq ?_
  dsimp [A]
  field_simp

theorem clipping_TV_of_KL {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {eta h R p : ℝ}
    (heta : 0<eta) (hh : 0≤h) (hbudget : h*R^2/eta≤1)
    (hKL : klDiv P Q≤ENNReal.ofReal ((h*R^2/eta)*(4:ℝ)^(-p))) :
    SqrtDiffusion.totalVariationDistance P Q≤(2:ℝ)^(-p) := by
  have h0 : 0≤(h*R^2/eta)*(4:ℝ)^(-p):=by positivity
  have H:=SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le P Q _ h0 hKL
  have hpow : (4:ℝ)^(-p)=((2:ℝ)^(-p))^2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),pow_two]
  refine H.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hbudget
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) _))).trans_eq ?_)
  rw [one_mul,hpow,Real.sqrt_sq_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)]

end SqrtDiffusion.CurrentUpper
