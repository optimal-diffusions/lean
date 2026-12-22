import SqrtDiffusion.CurrentUpper.SourceAddressPredictorReport

/-! A measurable decision report keeps the selected level, cached mean,
computed covariance statistic, predictor curve and its right-cell speed.
The selector bank and unused candidate arrays are omitted. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceBankStatistic (c : ProgramConfig) (score : ℝ → X → X)
    (v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m)) : ℝ:=
  fixedSelectorScalar (J:=J) (uniformClock c.a c.b) c.precision
    (Function.uncurry (SqrtDiffusion.Oracle.normalizedField score)) v

theorem measurable_sourceBankStatistic (c : ProgramConfig) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceBankStatistic (N:=N) (J:=J) (q:=q) c score):=by
  classical
  have hslice (i : Site N) : Measurable (fun p : X × SourceAugmentedNoise d J q (c.Jp*c.m) =>
      sourceBankStatistic c score ((i,p.1),p.2)):=by
    by_cases hi : i.val<N
    · by_cases hc : capacity J i.val hi=0
      · simp only [sourceBankStatistic,fixedSelectorScalar,dite_eq_left hi,hc,ite_true]
        exact measurable_const
      · simp only [sourceBankStatistic,fixedSelectorScalar,dite_eq_left hi,hc,ite_false]
        have hest:=measurable_estimate (q:=q) (Function.uncurry (SqrtDiffusion.Oracle.normalizedField score))
          (SqrtDiffusion.Oracle.measurable_normalizedField hs) (uniformClock c.a c.b i) c.precision
        have hpair : Measurable (fun p : X × SourceAugmentedNoise d J q (c.Jp*c.m) => (p.1,p.2.1)):=
          measurable_fst.prodMk measurable_snd.fst
        have hraw:=hest.comp hpair
        simpa only [Function.comp_def] using hraw
    · simp only [sourceBankStatistic,fixedSelectorScalar,dite_eq_right hi]
      exact measurable_const
  have hraw : Measurable (fun p : Site N × (X × SourceAugmentedNoise d J q (c.Jp*c.m)) =>
      sourceBankStatistic c score ((p.1,p.2.1),p.2.2)):=measurable_from_prod_countable_right hslice
  exact hraw.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

abbrev SourceStatedDecision (d J : ℕ):=Level J ×
  (EuclideanSpace ℝ (Fin d) × (ℝ × ((ℝ → EuclideanSpace ℝ (Fin d))×(ℝ → EuclideanSpace ℝ (Fin d)))))

def sourceStatedDecision (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m)) : SourceStatedDecision d J:=
  let l:=sourceAugmentedLabels c score v
  (l.1.2,l.2.2.1,sourceBankStatistic c score v,sourceAddressPredictorReport c hm hr score l.1 l.2)

theorem measurable_sourceStatedDecision (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceStatedDecision (N:=N) (J:=J) (q:=q) c hm hr score):=by
  have hl:=measurable_sourceAugmentedLabels (N:=N) (J:=J) (q:=q) c hab hN score hs
  have hpraw:=(measurable_sourceIndexedPredictorReport (N:=N) (J:=J) c hm hr score hs).comp hl
  exact hl.fst.snd.prodMk (hl.snd.snd.fst.prodMk ((measurable_sourceBankStatistic c score hs).prodMk hpraw))

end SqrtDiffusion.CurrentUpper
