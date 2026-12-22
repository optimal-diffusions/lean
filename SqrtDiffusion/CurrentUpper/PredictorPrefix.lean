import SqrtDiffusion.CurrentUpper.NearRegularFlow
import SqrtDiffusion.CurrentUpper.PredictorRegularData
import SqrtDiffusion.CurrentUpper.PredictorLocalSpeed
import SqrtDiffusion.CurrentUpper.PredictorPrefixCore
import SqrtDiffusion.Predictor.NovemberExactFlowInverse
import SqrtDiffusion.Predictor.PicardContractionAbstract

/-! The sharp causal predictor theorem at a literal regular point, with
strict-before accuracy and all analytic/numerical gates calibrated. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

def sourceOracleAccuracy : ℝ := 1/3008

theorem sourceOracleAccuracy_margins : 0<sourceOracleAccuracy ∧ 94*sourceOracleAccuracy≤1/32 := by
  norm_num [sourceOracleAccuracy]

/-- At every completed prefix the literal current predictor has position
error at most t epsilon_h/2, and speed gap at most epsilon_h/2 on each closed
constructed cell. The current node's score is never an accuracy premise. -/
theorem source_predictor_prefix_cells (S : SourcePredictorCalibration)
    (hphys : S.source.tuning.sigmaScale≤predictorPhysicalReserve S.source.tuning.analytic.amp)
    {d : ℕ} (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d)) (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    let T := S.source.tuning
    let p := T.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    let Creg := sourceRegularityCoefficient T.analytic.amp
    let lev := 4*c.sigma/h
    let A := T.mesh hη hη1
    let mesh := squareMesh h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
    let raw := sourceOracle mesh cache oracle
    let flow := exactElapsed prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    let velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
    ∀ n≤(c.Jp+1)*c.m,sourceAccurateBefore mesh s sourceOracleAccuracy (Real.sqrt (η*lev)) z cache oracle
      (SqrtDiffusion.Channel.posteriorMean prior) n →
      (∀ k≤n,‖position mesh z cache raw k-flow (mesh.time k)‖≤mesh.time k*Real.sqrt (η*lev)/2) ∧
      (∀ i<n,∀ t∈Icc (mesh.time i) (mesh.time (i+1)),
        ‖causalPoint mesh (squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1) z cache raw i t-flow t‖≤t*Real.sqrt (η*lev)/2 ∧
        ‖causalVelocity mesh (squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1) z cache raw i t-velocity t‖≤Real.sqrt (η*lev)/2) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz n hn hacc
  let εh := Real.sqrt (η*lev)
  let centered := exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
  let trueCache := SqrtDiffusion.Channel.posteriorMean prior s z
  let post := fun u x => SqrtDiffusion.Channel.posteriorMean prior (s+u) x
  let L := regularTubeConstant Creg*lev
  have hC : 2≤p.Cstar := by change 2≤S.Cstar; linarith only [S.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have hσc : c.sigma≤T.sigmaScale := div_le_self T.sigmaScale_pos.le g.confidence
  have hg := admissible_tube_margins T.analytic.amp_pos g.step hσc hphys g.dimension hη.le hh hhi
  have hlev : 0≤lev := zero_le_one.trans hg.2.2.1
  have hell0 : 0<p.ell d := zero_lt_one.trans_le g.confidence
  have hpars := admissible_parameter_margins g.step (zero_lt_one.trans_le g.dimension) hell0.le hlo hhi
  have hsigmaell : c.sigma*(p.ell d)=T.sigmaScale := by
    change (T.sigmaScale/(p.ell d))*(p.ell d)=T.sigmaScale
    field_simp [hell0.ne']
  have hsmall : (p.ell d)*η*h*c.D≤1 := by
    have hs := hpars.2.2.1
    rw [hsigmaell] at hs
    exact hs.trans (T.sigmaScale_le_half.trans (by norm_num))
  have hnumeric := source_regular_numerical_controls S.source prior hDprior hmom hh hell0.le
    (zero_le_one.trans g.dimension) hlev hη hη1 hsmall z hz
  have htube := near_regular_flow S hphys hd hds hε hε1 hδ hδ1 hη hη1 prior hDprior hmom hh z hhi hz
  have hCreg : 0≤Creg := zero_le_one.trans (sourceRegularityCoefficient_bounds T.analytic.amp_pos).1
  have hL : 0≤L := mul_nonneg (le_trans (mul_nonneg (by norm_num) hCreg)
    (le_max_right (4*regularTubeBudget) (16*Creg))) hlev
  have hshort : 23*L*h≤1/2 := by
    calc
      23*L*h=23*(regularTubeConstant Creg)*h*lev := by dsimp only [L]; ring
      _≤1/2 := htube.2
  have hcache : ∀ u∈Icc (0:ℝ) h,‖Real.exp u • (cache-trueCache)‖≤2*sourceOracleAccuracy*εh := by
    intro u hu
    have hroot : 1≤Real.sqrt c.D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt g.dimension
    have hmax : 1≤max (Real.sqrt c.D) (η*c.D) := hroot.trans (le_max_left _ _)
    have hhσ : h≤c.sigma := hhi.trans (div_le_self g.step.le hmax)
    have hhhalf : h≤1/2 := hhσ.trans (hσc.trans T.sigmaScale_le_half)
    have hexp : Real.exp u≤2 := (exp_le_one_add_two_mul hu.1 (hu.2.trans hhhalf)).trans (by linarith only [hu.2,hhhalf])
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hb := mul_le_mul hexp hacc.1 (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
    exact hb.trans_eq (by ring)
  have hcenter (u : ℝ) : velocity u=Real.exp u • trueCache+centered u := by
    dsimp only [velocity,centered,exactCenteredVelocity,trueCache]
    abel
  have hnear : ∀ u∈Icc (0:ℝ) h,∀ x,‖x-flow u‖≤h*εh →
      ‖post u x-velocity u‖≤L*‖x-flow u‖ := by
    intro u hu x hx
    have ht := htube.1 u hu
    have hself : ‖flow u-flow u‖≤h*εh := by rw [sub_self,norm_zero]; positivity
    have hm := ht.lipschitz (flow u) x hself hx
    exact hm
  have hnode : ∀ k,c.m ≤ k → k<n →
      ‖oracle k (position mesh z cache raw k)-post (mesh.time k) (position mesh z cache raw k)‖≤2*sourceOracleAccuracy*εh := by
    intro k hk hkn
    exact hacc.2 k hk hkn
  have hlocal := source_local_speed_from_accuracy hh A.2.2.1 A.2.2.2.1 z cache trueCache oracle
    flow velocity centered post hn (Real.sqrt_nonneg _) sourceOracleAccuracy_margins.1.le hL
    sourceOracleAccuracy_margins.2 hshort hcenter hcache hnumeric.1 hnode hnear
    (fun i hi hmi θ hθ => hnumeric.2 i (hi.trans_le hn) hmi θ hθ)
  exact source_sharp_prefix_induction hh A.2.2.1 A.2.2.2.1 z cache raw flow velocity n hn
    (exactElapsed_initial prior hDprior hmom _ z)
    (fun t ht => exactElapsed_hasDerivWithinAt prior hDprior hmom hh.le z ht) hlocal

end SqrtDiffusion.CurrentUpper
