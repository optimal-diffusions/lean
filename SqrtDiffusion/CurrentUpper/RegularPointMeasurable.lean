import SqrtDiffusion.CurrentUpper.FlowJets

/-! The literal regular starting set is Borel. Its all-time, all-order
bounds are intersections of closed sets in the initial point; smoothness
and derivative existence follow from the original ODE for every point. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal ContDiff
set_option maxHeartbeats 200000
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {Dprior s h : ℝ} (hDprior : 0≤Dprior)
variable (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
variable (hh : 0<h)

theorem continuous_initial_covariance_frobenius (t : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ ι => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t)
      (exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t)))) := by
  have hpair : Continuous (fun z : EuclideanSpace ℝ ι => (z,t)):=continuous_id.prodMk continuous_const
  have hraw:=(continuous_exactElapsed_joint prior (s:=s) hDprior hmom hh).comp hpair
  have hy : Continuous (fun z : EuclideanSpace ℝ ι =>
      exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t):=by
    simpa only [Function.comp_def] using hraw
  have hp : Continuous (fun z : EuclideanSpace ℝ ι => (s+t,
      exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t)):=continuous_const.prodMk hy
  have hcraw:=(continuous_posteriorCovariance_joint prior (memLp_prior_of_nn_moment prior hmom)).comp hp
  have hc : Continuous (fun z : EuclideanSpace ℝ ι => Channel.posteriorCovariance prior (s+t)
      (exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t)):=by
    simpa only [Function.comp_def] using hcraw
  have he (i j : ι) : Continuous (fun z : EuclideanSpace ℝ ι => channelCovarianceMatrix prior (s+t)
      (exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t) i j):=
    (hc.clm_apply (continuous_const (y:=EuclideanSpace.basisFun ι ℝ i))).inner
      (continuous_const (y:=EuclideanSpace.basisFun ι ℝ j))
  apply Real.continuous_sqrt.comp
  unfold frobeniusSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (he i j).pow 2

theorem measurableSet_regularPoint (ell D lev Creg : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ ι | RegularPoint prior (s:=s) hDprior hmom hh ell D lev Creg z} := by
  let good : Set (EuclideanSpace ℝ ι):={z | Channel.posteriorThetaExponentialMoment prior s z≤Real.exp (16*D)}
  let cov : Set (EuclideanSpace ℝ ι):={z | ∀ t∈Ioc (0:ℝ) h,
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t)
      (exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t)))≤Creg*lev}
  let first : Set (EuclideanSpace ℝ ι):={z | ∀ t∈Ioc (0:ℝ) h,
    ‖iteratedDerivWithin 1 (exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (Icc (0:ℝ) h) t‖≤Creg*Real.sqrt lev*(ell*D+1/h)}
  let higher : Set (EuclideanSpace ℝ ι):={z | ∀ k : ℕ,∀ t∈Ioc (0:ℝ) h,
    ‖iteratedDerivWithin k (exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (Icc (0:ℝ) h) t‖≤Real.sqrt lev*(k.factorial:ℝ)*(Creg/t)^k}
  have hpair : Measurable (fun z : EuclideanSpace ℝ ι => (s,z)):=measurable_const.prodMk measurable_id
  have hraw:=(Channel.measurable_posteriorThetaExponentialMoment prior).comp hpair
  have htheta : Measurable (fun z : EuclideanSpace ℝ ι => Channel.posteriorThetaExponentialMoment prior s z):=by
    simpa only [Function.comp_def] using hraw
  have hg : MeasurableSet good:=measurableSet_le htheta measurable_const
  have hc : IsClosed cov:=by
    simp only [cov,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (continuous_initial_covariance_frobenius prior (s:=s) hDprior hmom hh t) continuous_const
  have hf : IsClosed first:=by
    simp only [first,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_le (continuous_initial_iterated_velocity prior (s:=s) hDprior hmom hh 1 ⟨ht.1.le,ht.2⟩).norm continuous_const
  have hhigher : IsClosed higher:=by
    simp only [higher,ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_le (continuous_initial_iterated_velocity prior (s:=s) hDprior hmom hh k ⟨ht.1.le,ht.2⟩).norm continuous_const
  have he : {z : EuclideanSpace ℝ ι | RegularPoint prior (s:=s) hDprior hmom hh ell D lev Creg z}=
      good∩cov∩first∩higher:=by
    ext z
    constructor
    · intro hz
      exact ⟨⟨⟨hz.good,hz.covariance⟩,by simpa only [first,mem_ofPred_eq,iteratedDerivWithin_one] using hz.first⟩,hz.higher⟩
    · rintro ⟨⟨⟨hgood,hcov⟩,hfirst⟩,hhigher⟩
      refine ⟨hgood,?_,hcov,?_,hhigher⟩
      · intro k t ht
        exact (contDiffOn_exactCenteredVelocity_all prior (s:=s) hDprior hmom hh z (k+1)).differentiableOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_self k) (uniqueDiffOn_Icc hh) t ⟨ht.1.le,ht.2⟩
      · simpa only [first,mem_ofPred_eq,iteratedDerivWithin_one] using hfirst
  rw [he]
  exact ((hg.inter hc.measurableSet).inter hf.measurableSet).inter hhigher.measurableSet

end SqrtDiffusion.CurrentUpper
