import SqrtDiffusion.CurrentUpper.SourceSiteLaws
import SqrtDiffusion.CurrentUpper.PosteriorTypical

/-! Actual G1, G2 and G3 exceptional probabilities at one deterministic
site. Every event is evaluated under the original product law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem state_event_measure (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
    P.law {v : P.Data | v.1∈A}=(Channel.outputLaw prior P.time) A := by
  have hm:=P.state_measurePreserving
  have H:=Measure.map_apply (μ:=P.law) hm.measurable hA
  rw [hm.map_eq] at H
  exact H.symm

theorem time_cutoff : P.time≤-Real.log P.delta/2 :=
  (uniformClock_mem P.gridSetup.count P.gridSetup.time.le P.site).2

theorem finest_failure_probability :
    P.law {v : P.Data | ¬P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))}≤
      ENNReal.ofReal (Real.exp (-(P.parameters.ell d))) := by
  let bad : Set (EuclideanSpace ℝ (Fin d)):=
    {z | ¬P.covariance z≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))}
  have hb : MeasurableSet bad:=(measurableSet_le P.covariance_continuous.measurable measurable_const).compl
  have H:=posterior_typical_good_tail prior P.hdelta P.time_cutoff
    (zero_le_one.trans P.gridSetup.confidence)
  have hsub : bad⊆{z | Real.exp (16*(Channel.intrinsicDimension (Fintype.card (Fin d)) P.delta prior.support+
      P.parameters.ell d))<Channel.posteriorThetaExponentialMoment prior P.time z}:=by
    intro z hz
    by_contra hnot
    have hm : Channel.posteriorThetaExponentialMoment prior P.time z≤Real.exp (16*P.config.D):=by
      apply (le_of_not_gt hnot).trans
      apply Real.exp_le_exp.mpr
      have hi:=P.intrinsic
      simp only [Fintype.card_fin] at *
      change 16*(Channel.intrinsicDimension d P.delta prior.support+P.parameters.ell d)≤16*(P.ds+P.parameters.ell d)
      linarith
    exact hz (source_good_finest_covariance prior P.time z hm (source_grid_finest_level P.parameters P.gridSetup))
  have hp : (Channel.outputLaw prior P.time).real bad≤Real.exp (-(P.parameters.ell d)):=
    (measureReal_mono hsub).trans H
  calc
    _=(Channel.outputLaw prior P.time) bad:=P.state_event_measure bad hb
    _=ENNReal.ofReal ((Channel.outputLaw prior P.time).real bad):=(ofReal_measureReal).symm
    _≤_:=ENNReal.ofReal_le_ofReal hp

theorem regularity_failure_probability (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    P.law {v : P.Data | P.covariance v.1≤128*(P.atLength j hj).level ∧ v.1∉(P.atLength j hj).regular}≤
      ENNReal.ofReal (2*Real.exp (-(P.parameters.ell d)/4)) := by
  let Q:=P.atLength j hj
  let bad : Set (EuclideanSpace ℝ (Fin d)):=
    {z | P.covariance z≤128*Q.level} \ Q.regular
  have hb : MeasurableSet bad:=(measurableSet_le P.covariance_continuous.measurable measurable_const).diff Q.regular_measurable
  have H:=regularity_exception_current S.source P.hd P.hds P.hdsd P.hepsilon P.hepsilon_one P.hdelta P.hdelta_one
    P.heta P.heta_one prior P.intrinsic P.hDprior P.moment P.time_cutoff Q.hh Q.lower Q.upper
  exact (P.state_event_measure bad hb).trans_le H

theorem selector_failure_probability :
    P.law {v : P.Data | (v.1,v.2.1)∈P.selectorBad}≤
      ENNReal.ofReal ((6+2048*(P.parameters.Csel+1))*Real.exp (-(P.parameters.ell d)/1024)+
        nativeBankFactor 17 P.parameters.cSigma*
          availableWeight (P.parameters.scaleCount d) (P.config.hf (P.parameters.gridCount d)) P.site*
          P.esc^2*(P.parameters.ell d)^4/P.eta) := by
  have hm:=P.selector_measurePreserving
  have Hmap:=Measure.map_apply (μ:=P.law) hm.measurable P.selectorBad_measurable
  rw [hm.map_eq] at Hmap
  have hIntr : SqrtDiffusion.Digestion.intrinsic prior P.delta≤P.ds:=by
    simpa only [SqrtDiffusion.Digestion.intrinsic,Fintype.card_fin] using P.intrinsic
  have H:=selector_single_site_calibrated S.source.selector P.hd P.hds P.hdsd P.hepsilon P.hepsilon_one
    P.hdelta P.hdelta_one P.heta P.heta_one prior hIntr P.score P.score_measurable P.risk P.site P.live
  exact Hmap.symm.trans_le H

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
