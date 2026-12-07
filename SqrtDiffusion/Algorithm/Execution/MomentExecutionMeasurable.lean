import SqrtDiffusion.Algorithm.Execution.MomentDataMeasurable
import SqrtDiffusion.Tests.ExactTestHistoryMeasurability

/-! # Jointly measurable actual moment results and physical traces -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
universe u v
variable {ι : Type u} [Fintype ι] {α : Type v} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))
variable (u v δ : α → ℝ) (x cache nominal : α → EuclideanSpace ℝ ι)
variable (N : ℕ) (gs : α → Fin N → EuclideanSpace ℝ ι)
variable (hu : Measurable u) (hv : Measurable v) (hδ : Measurable δ)
variable (hx : Measurable x) (hc : Measurable cache) (hn : Measurable nominal) (hg : Measurable gs)

include hu hx hδ hg in
theorem measurable_momentProbeQuery (i : Fin N) :
    Measurable (fun a => momentProbeQuery (u a) (x a) (δ a) N (gs a) i) := by
  apply measurable_scoreQuery hu
  exact hx.add ((Tests.measurable_historyExactProbeCommonStep u δ x N gs hu hδ hx hg).smul
    ((measurable_pi_apply i).comp hg))

include hscore hu hx hδ hg in
theorem measurable_momentProbeEvent (i : Fin N) :
    Measurable (fun a => scoreEvent score (momentProbeQuery (u a) (x a) (δ a) N (gs a) i)) := by
  have hq := measurable_momentProbeQuery u δ x N gs hu hδ hx hg i
  have hp := hx.add ((Tests.measurable_historyExactProbeCommonStep u δ x N gs hu hδ hx hg).smul
    ((measurable_pi_apply i).comp hg))
  have hvariance : Measurable (fun a => Oracle.noiseVariance (u a)) := by
    unfold Oracle.noiseVariance; fun_prop
  have hscale : Measurable (fun a => Oracle.noiseScale (u a)) := by
    unfold Oracle.noiseScale; fun_prop
  exact hq.prodMk (hscore.comp (hvariance.prodMk (hscale.smul hp)))

include hscore hu hx in
theorem measurable_scoreEvent_mk :
    Measurable (fun a => scoreEvent score (⟨u a, x a⟩ : Oracle.ScoreEvaluation)) := by
  have hvariance : Measurable (fun a => Oracle.noiseVariance (u a)) := by
    unfold Oracle.noiseVariance; fun_prop
  have hscale : Measurable (fun a => Oracle.noiseScale (u a)) := by
    unfold Oracle.noiseScale; fun_prop
  exact (measurable_scoreQuery hu hx).prodMk
    (hscore.comp (hvariance.prodMk (hscale.smul hx)))

include hscore hu hv hδ hx hc hn hg in
theorem measurable_runCachedMoment_data :
    Measurable (fun a => Tests.runExactMomentCached (Oracle.normalizedField score)
      (u a) (v a) (x a) (cache a) (nominal a) (δ a) N (gs a)) := by
  have hF := Oracle.measurable_normalizedField hscore
  have hstep := Tests.measurable_historyExactProbeCommonStep u δ x N gs hu hδ hx hg
  have hstats := Tests.measurable_historyRunExactMomentCached_statistics
    (Oracle.normalizedField score) hF u v δ x cache nominal N gs hu hv hδ hx hc hn hg
  apply measurable_momentRun hstep hn ((hv.inv.smul hn).sub hc)
    (Measurable.of_eval (Tests.measurable_historyRunExactMomentCached_probe
      (Oracle.normalizedField score) hF u v δ x cache nominal N gs hu hv hδ hx hc hn hg))
    hstats.1 hstats.2
  exact measurable_queryList_ofFn (measurable_momentProbeQuery u δ x N gs hu hδ hx hg)

include hscore hu hv hδ hx hc hg in
theorem measurable_runMoment_data :
    Measurable (fun a => Tests.runExactMoment (Oracle.normalizedField score)
      (u a) (v a) (x a) (cache a) (δ a) N (gs a)) := by
  have hF := Oracle.measurable_normalizedField hscore
  have hn' := hF.comp (hu.prodMk hx)
  have hm := measurable_runCachedMoment_data score hscore u v δ x cache
    (fun a => Oracle.normalizedField score (u a) (x a)) N gs hu hv hδ hx hc hn' hg
  have he := (comap_measurable (momentDataEquiv N (ι := ι))).comp hm
  apply measurable_comap_iff.2
  exact he.fst.prodMk (he.snd.fst.prodMk (he.snd.snd.fst.prodMk
    (he.snd.snd.snd.fst.prodMk (he.snd.snd.snd.snd.fst.prodMk
      (he.snd.snd.snd.snd.snd.fst.prodMk
        (measurable_queryList_head (measurable_scoreQuery hu hx)
          (measurable_momentProbeQuery u δ x N gs hu hδ hx hg)))))))

include hscore hu hv hδ hx hc hn hg in
theorem measurable_cachedMoment_run :
    Measurable (fun a => run score
      (cachedMomentProgram (u a) (v a) (x a) (cache a) (nominal a) (δ a) N (gs a))) := by
  simp only [run_cachedMomentProgram]
  exact (measurable_runCachedMoment_data score hscore u v δ x cache nominal N gs hu hv hδ hx hc hn hg).prodMk
    (measurable_scoreTrace_ofFn (measurable_momentProbeEvent score hscore u δ x N gs hu hδ hx hg))

include hscore hu hv hδ hx hc hg in
theorem measurable_moment_run :
    Measurable (fun a => run score (momentProgram (u a) (v a) (x a) (cache a) (δ a) N (gs a))) := by
  simp only [run_momentProgram]
  exact (measurable_runMoment_data score hscore u v δ x cache N gs hu hv hδ hx hc hg).prodMk
    (measurable_scoreTrace_head (measurable_scoreEvent_mk score hscore u x hu hx)
      (measurable_momentProbeEvent score hscore u δ x N gs hu hδ hx hg))

end SqrtDiffusion.Algorithm.Execution
