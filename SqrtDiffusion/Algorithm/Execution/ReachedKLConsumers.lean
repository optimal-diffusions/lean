import SqrtDiffusion.Algorithm.Execution.ExecutedKLReplica

/-! Literal reached-prefix probability consumers. The seed map may be arbitrary
for these outer-measure subset bounds; measurable operational history specialization
and derivation of KLScoreHyp remain separate source obligations. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem prefixKLReplicaFailure_good_median_bound
    (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (ha : 0<P.a) (hJc : 0<P.Jcov) (η : ℝ)
    (hreach : prefixKLTestReached (run score (dirApproxV3KLPrefixProgram P s h z sd)).1)
    (hgood : ¬prefixKLReplicaFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1) :
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J P.Jcov z
      (Oracle.normalizedField score s z) sd.gauss-
      Tests.approxKLExactStatistic prior s (Real.exp (3*h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss|≤η := by
  apply Tests.approxKLFieldStatistic_sub_exact_le prior (Oracle.normalizedField score)
    s (Real.exp (3*h)) P.a η P.J P.Jcov z (Oracle.normalizedField score s z) sd.gauss hJc
  intro i
  apply le_of_not_gt
  intro hi
  exact hgood ((prefixKLReplicaFailure_run_iff prior P s h z sd score ha η).2 ⟨hreach,i,hi⟩)

variable {H : Type*} [MeasurableSpace H]
theorem prefixKLReplicaFailure_retained_measure_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (score : ℝ→E→E) (hscore : Measurable (Function.uncurry score))
    (s h R_c c Cdom trB Bδ ε θ L2 : ℝ)
    (hh : 0≤h) (ha : 0<P.a) (hR : 0<R_c) (hc : 0<c) (hCd : 0≤Cdom)
    (htr : 0≤trB) (hB : 0≤Bδ)
    (z : H→E) (hz : Measurable z) (baseSeeds : H→DirApproxV3KLSeeds P ι)
    (barX : Fin (P.J+2)→H→E) (hb : ∀ j,Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3*h)) P.a
      R_c c Cdom trB Bδ ε P.J z (fun x => Oracle.normalizedField score s (z x)) barX)
    (hθ : 0<θ) (hL2 : 0<L2) :
    ((μ.prod (Tests.klArrayLaw (ι := ι) P.J P.Jcov)).restrict
      (Tests.klRetentionAll prior s (Real.exp (3*h)) P.a P.J P.Jcov z
        (fun x => Oracle.normalizedField score s (z x)) barX))
      {p | let sd := {(baseSeeds p.1) with gauss := p.2}
        prefixKLReplicaFailure prior P s h (z p.1) (θ/L2)
          (run score (dirApproxV3KLPrefixProgram P s h (z p.1) sd)).1}≤
      (P.Jcov : ℝ≥0∞)*ENNReal.ofReal
        (8*(Cdom*Real.exp (1+c/(2*R_c)+trB/2))*(1+Bδ)*(Real.exp (3*h)-1)^2*ε^2*L2^2/(P.a*θ^2)) := by
  have hcache : Measurable (fun x => Oracle.normalizedField score s (z x)) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)
  have hv : 1≤Real.exp (3*h) := Real.one_le_exp (by positivity)
  refine (measure_mono ?_).trans (Tests.klFirstFailure_retained_le μ prior (Oracle.normalizedField score)
    s (Real.exp (3*h)) P.a R_c c Cdom trB Bδ ε P.J P.Jcov hv ha hR hc hCd htr hB
    z (fun x => Oracle.normalizedField score s (z x)) barX hz hcache hb hyp θ L2 hθ hL2)
  intro p hp
  have hbad := (prefixKLReplicaFailure_run_iff prior P s h (z p.1)
    {(baseSeeds p.1) with gauss := p.2} score ha (θ/L2)).1 hp
  exact hbad.2

theorem prefixKLReplicaFailure_measure_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (score : ℝ→E→E) (hscore : Measurable (Function.uncurry score))
    (s h R_c c Cdom trB Bδ ε θ L2 : ℝ)
    (hh : 0≤h) (ha : 0<P.a) (hR : 0<R_c) (hc : 0<c) (hCd : 0≤Cdom)
    (htr : 0≤trB) (hB : 0≤Bδ)
    (z : H→E) (hz : Measurable z) (baseSeeds : H→DirApproxV3KLSeeds P ι)
    (barX : Fin (P.J+2)→H→E) (hb : ∀ j,Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3*h)) P.a
      R_c c Cdom trB Bδ ε P.J z (fun x => Oracle.normalizedField score s (z x)) barX)
    (hθ : 0<θ) (hL2 : 0<L2) :
    (μ.prod (Tests.klArrayLaw (ι := ι) P.J P.Jcov))
      {p | let sd := {(baseSeeds p.1) with gauss := p.2}
        prefixKLReplicaFailure prior P s h (z p.1) (θ/L2)
          (run score (dirApproxV3KLPrefixProgram P s h (z p.1) sd)).1}≤
      ((P.Jcov*((P.J+2)*2) : ℕ) : ℝ≥0∞)*
        (μ Set.univ*ENNReal.ofReal (Real.exp (-R_c/(2*c))))+
      (P.Jcov : ℝ≥0∞)*ENNReal.ofReal
        (8*(Cdom*Real.exp (1+c/(2*R_c)+trB/2))*(1+Bδ)*(Real.exp (3*h)-1)^2*ε^2*L2^2/(P.a*θ^2)) := by
  have hcache : Measurable (fun x => Oracle.normalizedField score s (z x)) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk hz)
  have hv : 1≤Real.exp (3*h) := Real.one_le_exp (by positivity)
  refine (measure_mono ?_).trans (Tests.klFirstFailure_probability_le μ prior (Oracle.normalizedField score)
    s (Real.exp (3*h)) P.a R_c c Cdom trB Bδ ε P.J P.Jcov hv ha hR hc hCd htr hB
    z (fun x => Oracle.normalizedField score s (z x)) barX hz hcache hb hyp θ L2 hθ hL2)
  intro p hp
  have hbad := (prefixKLReplicaFailure_run_iff prior P s h (z p.1)
    {(baseSeeds p.1) with gauss := p.2} score ha (θ/L2)).1 hp
  exact hbad.2
end SqrtDiffusion.Algorithm.Execution
