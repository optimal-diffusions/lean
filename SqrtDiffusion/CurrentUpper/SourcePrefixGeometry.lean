import SqrtDiffusion.CurrentUpper.SourceGeometryGate

/-! The literal strong predictor and full near-flow tube imply the Borel
numerical gate before each real source Gaussian draw. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

/-- Every regular, accurate strict prefix lies in the numerical gate.
This is pointwise and makes no measurability assertion about regularity. -/
theorem source_prefix_numerical_gate (S : SourceProbabilityCalibration)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    let T := S.source.source.tuning
    let p := T.nativeTable.install S.source.Cstar ds ε δ η
    let c := p.config d
    let Creg := sourceRegularityCoefficient T.analytic.amp
    let lev := 4*c.sigma/h
    let A := T.mesh hη hη1
    let mesh := squareMesh h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
    let raw := sourceOracle mesh cache oracle
    let flow := exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    let _velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
    ∀ n≤(c.Jp+1)*c.m,sourceAccurateBefore mesh s sourceOracleAccuracy (Real.sqrt (η*lev)) z cache oracle
      (SqrtDiffusion.Channel.posteriorMean prior) n →
      let t := mesh.time n
      let x := position mesh z cache raw n
      let y := flow t
      let anchor := Real.exp t • cache
      ()∈sourceNumericalGate prior (s+t) (T.ca*η*h) (p.ell d) regularTubeExponent
        (sourceProbabilityMomentConstant T.analytic.amp) c.D (regularTubeConstant Creg*lev) 1
        (fun _ : Unit => y) (fun _ => x) (fun _ => anchor) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz n hn hacc t x y anchor
  let εh := Real.sqrt (η*lev)
  let N := (c.Jp+1)*c.m
  let point := sourceRightGlue mesh.time
    (causalPoint mesh (squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1) z cache raw) z N
  have hC : 2≤p.Cstar := by change 2≤S.source.Cstar; linarith only [S.source.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have hell0 : 0<p.ell d := zero_lt_one.trans_le g.confidence
  have hσell : c.sigma*(p.ell d)=T.sigmaScale := by
    change (T.sigmaScale/(p.ell d))*(p.ell d)=T.sigmaScale
    field_simp [hell0.ne']
  have hmarg := source_probability_scalar_margins T.hca T.analytic.amp_pos g.step g.dimension hη hη1 hh
    g.confidence hσell S.reserve hlo hhi
  have hlev : 0≤lev := zero_le_one.trans hmarg.2.1
  have hεlev : εh≤Real.sqrt lev := Real.sqrt_le_sqrt
    (by nlinarith only [mul_le_mul_of_nonneg_right hη1 hlev])
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh A.2.2.1 c.Jp)
  have hzero : mesh.time 0=0 := elapsedTime_zero h c.m c.Jp
  have hterminal : mesh.time N=h := elapsedTime_terminal h c.Jp A.2.2.1
  have ht : t∈Icc (0:ℝ) h := ⟨hzero ▸ hclock.monotone (Nat.zero_le n),
    (hclock.monotone hn).trans_eq hterminal⟩
  have hread : point t=x := source_position_at_node (J:=c.Jp) hh A.2.2.1 A.2.2.2.1 z cache raw hn
  have hs := source_predictor_guarantee_strong S.source S.physical hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle hlo hhi hz n hn hacc
  have hdist : ‖x-y‖≤h*εh/2 := by
    have hb := (hs.1 t ⟨ht.1,le_rfl⟩).1
    change ‖point t-y‖≤h*εh/2 at hb
    rwa [hread] at hb
  have hanchor : ‖anchor-SqrtDiffusion.Channel.posteriorMean prior (s+t) x‖≤3*Real.sqrt lev := by
    have hb := (hs.1 t ⟨ht.1,le_rfl⟩).2
    change ‖SqrtDiffusion.Channel.posteriorMean prior (s+t) (point t)-anchor‖≤3*Real.sqrt lev at hb
    rw [hread] at hb
    exact (norm_sub_rev anchor (SqrtDiffusion.Channel.posteriorMean prior (s+t) x)).trans_le hb
  have hproxy : ‖anchor-SqrtDiffusion.Channel.posteriorMean prior (s+t) y‖≤2*Real.sqrt lev := by
    have hroot : 1≤Real.sqrt c.D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt g.dimension
    have hmax : 1≤max (Real.sqrt c.D) (η*c.D) := hroot.trans (le_max_left _ _)
    have hσc : c.sigma≤T.sigmaScale := div_le_self T.sigmaScale_pos.le g.confidence
    have hhhalf : h≤1/2 := (hhi.trans (div_le_self g.step.le hmax)).trans (hσc.trans T.sigmaScale_le_half)
    have hexp : Real.exp t≤2 := (exp_le_one_add_two_mul ht.1 (ht.2.trans hhhalf)).trans (by linarith only [ht.2,hhhalf])
    have hcache : ‖Real.exp t • (cache-SqrtDiffusion.Channel.posteriorMean prior s z)‖≤2*sourceOracleAccuracy*εh := by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hb := mul_le_mul hexp hacc.1 (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
      exact hb.trans_eq (by ring)
    have hv := regular_velocity_bound prior hDprior hmom hh z hz ht
    have he : anchor-SqrtDiffusion.Channel.posteriorMean prior (s+t) y=
        Real.exp t • (cache-SqrtDiffusion.Channel.posteriorMean prior s z)-
        exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z t := by
      dsimp only [anchor,y,flow,exactCenteredVelocity,exactElapsedVelocity]
      rw [smul_sub]
      abel
    rw [he]
    have hb := (norm_sub_le _ _).trans (add_le_add hcache hv)
    have hc : 2*sourceOracleAccuracy≤1 := by norm_num [sourceOracleAccuracy]
    nlinarith only [hb,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (η*lev)),hεlev]
  have htube := (near_regular_flow S.source S.physical hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z hhi hz).1 t ht
  have hdist' : ‖x-y‖≤h*εh := hdist.trans (by nlinarith only [mul_nonneg hh.le (Real.sqrt_nonneg (η*lev))])
  have hbudget (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w-y‖≤h*εh) :
      sourceRadialBudget prior regularTubeExponent (s+t) w≤
        ENNReal.ofReal (Real.exp (sourceProbabilityMomentConstant T.analytic.amp*c.D)) := by
    have hb := htube.moment w hw
    unfold sourceRadialBudget
    rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (.of_forall fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hb.2.trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans g.dimension)
  have hself : ‖y-y‖≤h*εh := by rw [sub_self,norm_zero]; positivity
  exact source_geometry_mem_gate prior T.hca T.analytic.amp_pos g.step g.dimension hη hη1 hh g.confidence
    hσell S.reserve hlo hhi y x anchor hdist hproxy hanchor (hbudget y hself) (hbudget x hdist')
    (htube.covariance x hdist')

end SqrtDiffusion.CurrentUpper
