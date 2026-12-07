import SqrtDiffusion.Algorithm.DigestionCalibration
import SqrtDiffusion.Algorithm.NovemberGridAnalyticPanelInput
import SqrtDiffusion.November.PersistenceWindowScale
import SqrtDiffusion.November.CorrectedDriverFisherIntegrability

/-! Absolute precision and the literal finest/coarsest mesh can feed
the existing true two-time square-root covariance bound. All scale
enlargements below live only in the estimates, not in the paid grid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.November SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Channel
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

set_option maxHeartbeats 350000 in
theorem analyticPanel_digest_persistence
    (prior : Measure V) [IsProbabilityMeasure prior]
    {Dmom eta a b δ ds ell cSigma C hf hc : ℝ}
    (hDmom : 0 ≤ Dmom)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dmom)
    (heta : eta ∈ Ioc 0 1) (hab : a ≤ b) (hδ : 0 < δ)
    (hb : b ≤ -Real.log δ/2)
    (hintr : intrinsicDimension (Fintype.card ι) δ prior.support ≤ ds)
    (hel : 1 ≤ ell) (hds : 0 ≤ ds) (hcSigma : 0 < cSigma)
    (hC : 1 ≤ C) (hhf : 0 < hf) (hhc : 0 < hc)
    (htiny : 16*C^2*cSigma ≤ (1/16200000:ℝ)^2)
    (hconf : Real.log (60000000*(4*C*(ds+ell))^2) ≤ 4*C*ell)
    (hfine : (cSigma/ell)/(2*(ds+ell)) ≤ hf)
    (hcoarse : hc ≤ (cSigma/ell)/max (Real.sqrt (ds+ell)) (eta*(ds+ell))) :
    TwoTimePersistence (analyticPanelBase prior hab)
      (visitCovariance prior hDmom hm heta.1.le hab) a b hf hc (cSigma/ell)
      (4000000*C/16) ((2+6*(Real.exp 1+1))*Real.exp (-(4*C*ell))) := by
  have hs : 0 < cSigma/ell := div_pos hcSigma (by linarith)
  have hD : 0 < ds+ell := by linarith
  have hmax : 0 < max (Real.sqrt (ds+ell)) (eta*(ds+ell)) :=
    (Real.sqrt_pos.2 hD).trans_le (le_max_left _ _)
  have hH : max (Real.sqrt (ds+ell)) (eta*(ds+ell))*hc ≤ cSigma/ell := by
    have H := (le_div_iff₀ hmax).mp hcoarse
    simpa only [mul_comm] using H
  have hη' : eta*(4*ds+4*ell) ≤ 4*(cSigma/ell)/hc := by
    apply (le_div_iff₀ hhc).2
    have hx := mul_le_mul_of_nonneg_right
      (le_max_right (Real.sqrt (ds+ell)) (eta*(ds+ell))) hhc.le
    nlinarith only [hx,hH]
  have hs' : Real.sqrt (4*ds+4*ell) ≤ 4*(cSigma/ell)/hc := by
    rw [show 4*ds+4*ell=4*(ds+ell) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    rw [show Real.sqrt (4:ℝ)=2 by
      rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
    apply (le_div_iff₀ hhc).2
    have hx := mul_le_mul_of_nonneg_right
      (le_max_left (Real.sqrt (ds+ell)) (eta*(ds+ell))) hhc.le
    nlinarith only [hx,hH,hs.le]
  have hf' : 4*(cSigma/ell)/hf ≤ 2*(4*ds+4*ell) := by
    apply (div_le_iff₀ hhf).2
    have hx := (div_le_iff₀ (show 0<2*(ds+ell) by positivity)).mp hfine
    nlinarith only [hx]
  have ha : 0 < 16*C*cSigma := by positivity
  have small : C*(16*C*cSigma) ≤ (1/16200000:ℝ)^2 := by
    simpa only [show C*(16*C*cSigma)=16*C^2*cSigma by ring] using htiny
  have hc' : Real.log (60000000*(C*(4*ds+4*ell))^2) ≤ C*(4*ell) := by
    simpa only [show C*(4*ds+4*ell)=4*C*(ds+ell) by ring,
      show C*(4*ell)=4*C*ell by ring] using hconf
  have hi' : intrinsicDimension (Fintype.card ι) δ prior.support ≤ 4*ds :=
    hintr.trans (by linarith)
  have hσ : (16*C*cSigma)/(4*(C*(4*ell))) = cSigma/ell := by
    field_simp
    norm_num
  have hp : C*(4*ell) = 4*C*ell := by ring
  have H := persistence_manuscript_rows (hf:=hf) prior hDmom hm (by linarith : 1≤4*ell)
    hC heta ha (by positivity : 0≤4*ds) small hc' hδ hi' hab hb hhc
  dsimp only at H
  rw [hσ,hp] at H
  exact H hη' hs' hf' (CorrectedDriver.extended_channel_marginal prior hDmom hm heta.1 hab)

end SqrtDiffusion.Algorithm.Digestion
