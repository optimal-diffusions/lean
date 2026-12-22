import SqrtDiffusion.CurrentUpper.SourceNodes

/-! Record-free source-facing form of the actual local query-accuracy
probability bound. The only data are the manuscript's original hypotheses. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

theorem source_queries_accurate (S : SourceProbabilityCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ η esc Dprior s h : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hDprior : 0≤Dprior) (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (hend : s+h≤-Real.log δ/2)
    (hlo : let c := (sourceProblemParameters S ds ε δ η).config d
      c.sigma/(2*c.D)≤h)
    (hhi : let c := (sourceProblemParameters S ds ε δ η).config d
      h≤c.sigma/max (Real.sqrt c.D) (η*c.D))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score))
    (hrisk : SqrtDiffusion.Digestion.HeatScoreRisk prior δ score esc) :
    let T := S.source.source.tuning
    let p := sourceProblemParameters S ds ε δ η
    let c := p.config d
    let A := T.mesh hη hη1
    let mesh := squareMesh h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
    let lev := 4*c.sigma/h
    let εh := Real.sqrt (η*lev)
    let query := SqrtDiffusion.Oracle.normalizedField score
    let cache := query s
    let raw := fun v : EuclideanSpace ℝ (Fin d)×(Fin (c.Jp*c.m) → EuclideanSpace ℝ (Fin d)) =>
      sourceGaussianValue mesh s (T.ca*η*h) (cache v.1) (sourceFiniteNoise v.2) query
    let bad := {v : EuclideanSpace ℝ (Fin d)×(Fin (c.Jp*c.m) → EuclideanSpace ℝ (Fin d)) |
      RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev (sourceRegularityCoefficient T.analytic.amp) v.1 ∧
      ¬sourceAccurateBefore mesh s sourceOracleAccuracy εh v.1 (cache v.1) (raw v)
        (SqrtDiffusion.Channel.posteriorMean prior) ((c.Jp+1)*c.m)}
    ((SqrtDiffusion.Channel.outputLaw prior s).prod
      (Measure.pi fun _ : Fin (c.Jp*c.m) => stdGaussian (EuclideanSpace ℝ (Fin d)))).real bad≤
      sourceNodesConstant*(((c.Jp+1)*c.m:ℕ):ℝ)*(Real.exp (-(p.ell d)/8)+esc^2/εh^2) := by
  let P : SourceQueryProblem S d prior :=
    { ds := ds
      epsilon := ε
      delta := δ
      eta := η
      esc := esc
      Dprior := Dprior
      s := s
      h := h
      hd := hd
      hds := hds
      hepsilon := hε
      hepsilon_one := hε1
      hdelta := hδ
      hdelta_one := hδ1
      heta := hη
      heta_one := hη1
      hDprior := hDprior
      moment := hmom
      hh := hh
      endTime := hend
      lower := hlo
      upper := hhi
      score := score
      score_measurable := hscore
      risk := hrisk }
  exact P.queries_accurate

end SqrtDiffusion.CurrentUpper
