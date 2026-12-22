import SqrtDiffusion.CurrentUpper.RegularPointMeasurable
import SqrtDiffusion.CurrentUpper.SourceQueryProblem

/-! The actual startup-free Gaussian query-accuracy test is Borel on its
finite tape. This also makes the literal regular-and-inaccurate event Borel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {ι : Type} [Fintype ι] {r N : ℕ}
local notation "E" => EuclideanSpace ℝ ι

theorem measurableSet_sourceAccurateGaussian
    (prior : Measure E) [IsProbabilityMeasure prior]
    (mesh : NodalMesh r) (s a c ε : ℝ) (z cache : X → E)
    (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → E → E) (hq : ∀ u,Measurable (query u)) :
    MeasurableSet {p : X × (Fin N → E) | sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (Channel.posteriorMean prior) (mesh.startup+N)} := by
  let bad:=sourceTapeBad prior mesh s a c ε z cache query (N:=N)
  have he : {p : X × (Fin N → E) | sourceAccurateBefore mesh s c ε (z p.1) (cache p.1)
      (sourceGaussianValue mesh s a (cache p.1) (sourceFiniteNoise p.2) query)
      (Channel.posteriorMean prior) (mesh.startup+N)}=
      (Prod.fst ⁻¹' sourceTapeStart prior s c ε z cache)∩⋂ j : Fin N,(tapeFailure bad j.val)ᶜ := by
    ext p
    simp only [mem_ofPred_eq,sourceTape_accuracy_iff,mem_inter_iff,mem_preimage,mem_iInter,mem_compl_iff,bad]
  rw [he]
  refine ((measurableSet_sourceTapeStart prior s c ε z cache hz hc).preimage measurable_fst).inter
    (MeasurableSet.iInter fun j => ?_)
  have hb:=measurableSet_sourceTapeBad prior mesh s a c ε z cache hz hc query hq j
  have hm : Measurable (tapeNode (X:=X) (Noise:=E) j):=by
    exact (measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply (k.castLE j.isLt.le)).comp measurable_snd)).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  simpa only [tapeFailure,j.isLt,dite_true] using (hb.preimage hm).compl

namespace SourceQueryProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem regular_measurable (P : SourceQueryProblem S d prior) : MeasurableSet P.regular :=
  measurableSet_regularPoint prior P.hDprior P.moment P.hh P.ell P.config.D P.level P.Creg

theorem accurate_measurable (P : SourceQueryProblem S d prior) : MeasurableSet {p | P.accurate p} := by
  have hm : Measurable P.meanOracle.uncurry:=SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable
  have hc : Measurable P.cache:=hm.comp (measurable_const.prodMk measurable_id)
  have he : P.mesh.startup+P.nodeCount=(P.config.Jp+1)*P.config.m:=by
    change P.config.m+P.config.Jp*P.config.m=(P.config.Jp+1)*P.config.m
    ring
  have H:=measurableSet_sourceAccurateGaussian (N:=P.nodeCount) prior P.mesh P.s P.tilt
    sourceOracleAccuracy P.tolerance id P.cache measurable_id hc P.meanOracle
    (fun u => hm.comp (measurable_const.prodMk measurable_id))
  simpa only [he,accurate,rawOracle,id_eq] using H

theorem failure_measurable (P : SourceQueryProblem S d prior) : MeasurableSet P.failure :=
  (P.regular_measurable.preimage measurable_fst).inter P.accurate_measurable.compl

end SourceQueryProblem
end SqrtDiffusion.CurrentUpper
