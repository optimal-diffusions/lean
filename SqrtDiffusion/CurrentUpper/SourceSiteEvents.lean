import SqrtDiffusion.CurrentUpper.SourceSiteProblem

/-! The four literal tests at a deterministic site, on the actual state,
shared cache, selector bank and length-specific predictor Gaussian arrays. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

abbrev Data := EuclideanSpace ℝ (Fin d) ×
  ((Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d)) ×
    SourceGridNoise d (P.parameters.scaleCount d) (P.config.Jp*P.config.m))

def covariance (z : EuclideanSpace ℝ (Fin d)) : ℝ:=
  Real.sqrt (frobeniusSq (channelCovarianceMatrix prior P.time z))

def selectorBad : Set (EuclideanSpace ℝ (Fin d) × (Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d))):=
  fixedBankBad (J:=P.parameters.scaleCount d) prior P.config.a P.config.b P.config.precision P.config.sigma
    (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score)) P.site

structure Good (v : P.Data) : Prop where
  finest : P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))
  regularity : ∀ j : Level (P.parameters.scaleCount d),
    ∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
    P.covariance v.1≤128*(P.atLength j hj).level → v.1∈(P.atLength j hj).regular
  selector : capacity (P.parameters.scaleCount d) P.site.val P.live=0 ∨ (v.1,v.2.1)∉P.selectorBad
  accuracy : ∀ j : Level (P.parameters.scaleCount d),
    ∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
    v.1∈(P.atLength j hj).regular → (P.atLength j hj).accurate (v.1,v.2.2 j)

theorem covariance_continuous : Continuous P.covariance := by
  change Continuous (fun z : EuclideanSpace ℝ (Fin d) => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior P.time z)))
  have H:=continuous_initial_covariance_frobenius prior (s:=P.time) (h:=1) P.hDprior P.moment (by norm_num) 0
  simpa only [add_zero,exactElapsed_initial] using H

theorem selectorBad_measurable : MeasurableSet P.selectorBad :=
  measurableSet_fixedBankBad prior P.config.a P.config.b P.config.precision P.config.sigma
    (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score))
    (SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable) P.site

theorem good_measurable : MeasurableSet {v : P.Data | P.Good v} := by
  classical
  let finest : Set P.Data:={v | P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))}
  let regularity : Set P.Data:={v | ∀ j : Level (P.parameters.scaleCount d),
    ∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
    P.covariance v.1≤128*(P.atLength j hj).level → v.1∈(P.atLength j hj).regular}
  let selector : Set P.Data:={v | capacity (P.parameters.scaleCount d) P.site.val P.live=0 ∨ (v.1,v.2.1)∉P.selectorBad}
  let accuracy : Set P.Data:={v | ∀ j : Level (P.parameters.scaleCount d),
    ∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
    v.1∈(P.atLength j hj).regular → (P.atLength j hj).accurate (v.1,v.2.2 j)}
  have hf : MeasurableSet finest:=measurableSet_le (P.covariance_continuous.measurable.comp measurable_fst) measurable_const
  have hr : MeasurableSet regularity:=by
    simp only [regularity,ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    have hc : MeasurableSet {v : P.Data | P.covariance v.1≤128*(P.atLength j hj).level}:=
      measurableSet_le (P.covariance_continuous.measurable.comp measurable_fst) measurable_const
    have hb : MeasurableSet {v : P.Data | v.1∈(P.atLength j hj).regular}:=
      (P.atLength j hj).regular_measurable.preimage measurable_fst
    convert hc.compl.union hb using 1
    ext v
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq,imp_iff_not_or]
  have hs : MeasurableSet selector:=by
    by_cases hcap : capacity (P.parameters.scaleCount d) P.site.val P.live=0
    · simpa only [selector,hcap,true_or,ofPred_true] using MeasurableSet.univ (α:=P.Data)
    · have hb : MeasurableSet {v : P.Data | (v.1,v.2.1)∉P.selectorBad}:=by
        convert (P.selectorBad_measurable.preimage
          (measurable_fst.prodMk measurable_snd.fst)).compl using 1
        ext v
        rfl
      simpa only [selector,hcap,false_or] using hb
  have ha : MeasurableSet accuracy:=by
    simp only [accuracy,ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    have hr : MeasurableSet {v : P.Data | v.1∈(P.atLength j hj).regular}:=
      (P.atLength j hj).regular_measurable.preimage measurable_fst
    have hac : MeasurableSet {v : P.Data | (P.atLength j hj).accurate (v.1,v.2.2 j)}:=
      (P.atLength j hj).accurate_measurable.preimage
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd))
    convert hr.compl.union hac using 1
    ext v
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq,imp_iff_not_or]
  have he : {v : P.Data | P.Good v}=finest∩regularity∩selector∩accuracy:=by
    ext v
    exact ⟨fun hv => ⟨⟨⟨hv.finest,hv.regularity⟩,hv.selector⟩,hv.accuracy⟩,
      fun ⟨⟨⟨hfin,hreg⟩,hsel⟩,hacc⟩ => ⟨hfin,hreg,hsel,hacc⟩⟩
  rw [he]
  exact ((hf.inter hr).inter hs).inter ha

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
