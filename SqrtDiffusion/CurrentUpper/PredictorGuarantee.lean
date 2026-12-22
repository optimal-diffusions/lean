import SqrtDiffusion.CurrentUpper.PredictorPrefix
import SqrtDiffusion.CurrentUpper.PredictorReadout

/-! Literal strong predictor guarantee, with the global right-cell velocity
and the separate final-cell endpoint residual. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

/-- Current lem:predictor_strong, hence its full-horizon specialization.
All bounds use the actual global predictor; only the queries strictly before
n are constrained. The terminal residual is read from the final cell. -/
theorem source_predictor_guarantee_strong (S : SourcePredictorCalibration)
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
    let _velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
    ∀ n≤(c.Jp+1)*c.m,sourceAccurateBefore mesh s sourceOracleAccuracy (Real.sqrt (η*lev)) z cache oracle
      (SqrtDiffusion.Channel.posteriorMean prior) n →
      let W := squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
      let N := (c.Jp+1)*c.m
      let point := sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N
      let speed := sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N
      (∀ t∈Icc (0:ℝ) (mesh.time n),‖point t-flow t‖≤h*Real.sqrt (η*lev)/2 ∧
        ‖SqrtDiffusion.Channel.posteriorMean prior (s+t) (point t)-Real.exp t • cache‖≤3*Real.sqrt lev) ∧
      (∀ t∈Ico (0:ℝ) (mesh.time n),‖SqrtDiffusion.Channel.posteriorMean prior (s+t) (point t)-speed t‖≤Real.sqrt (η*lev)) ∧
      (n=N → ‖SqrtDiffusion.Channel.posteriorMean prior (s+h) (point h)-speed h‖≤Real.sqrt (η*lev)) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz n hn hacc
  let εh := Real.sqrt (η*lev)
  let trueCache := SqrtDiffusion.Channel.posteriorMean prior s z
  let centered := exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
  let post := fun u x => SqrtDiffusion.Channel.posteriorMean prior (s+u) x
  let L := regularTubeConstant Creg*lev
  have hprefix := source_predictor_prefix_cells S hphys hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle hlo hhi hz n hn hacc
  have hC : 2≤p.Cstar := by change 2≤S.Cstar; linarith only [S.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have hσc : c.sigma≤T.sigmaScale := div_le_self T.sigmaScale_pos.le g.confidence
  have hg := admissible_tube_margins T.analytic.amp_pos g.step hσc hphys g.dimension hη.le hh hhi
  have hlev : 0≤lev := zero_le_one.trans hg.2.2.1
  have hεlev : εh≤Real.sqrt lev := Real.sqrt_le_sqrt
    (by nlinarith only [mul_le_mul_of_nonneg_right hη1 hlev])
  have htube := near_regular_flow S hphys hd hds hε hε1 hδ hδ1 hη hη1 prior hDprior hmom hh z hhi hz
  have hCreg : 0≤Creg := zero_le_one.trans (sourceRegularityCoefficient_bounds T.analytic.amp_pos).1
  have hL : 0≤L := mul_nonneg (le_trans (mul_nonneg (by norm_num) hCreg)
    (le_max_right (4*regularTubeBudget) (16*Creg))) hlev
  have hshort : L*h≤1 := by
    have hs : 23*(L*h)≤1/2 := by
      convert htube.2 using 1
      dsimp only [L]
      ring
    nlinarith only [hs]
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
  have hnear : ∀ u∈Icc (0:ℝ) h,∀ x,‖x-flow u‖≤h*εh →
      ‖post u x-velocity u‖≤L*‖x-flow u‖ := by
    intro u hu x hx
    have ht := htube.1 u hu
    have hself : ‖flow u-flow u‖≤h*εh := by rw [sub_self,norm_zero]; positivity
    exact ht.lipschitz (flow u) x hself hx
  have hcenter : ∀ u∈Icc (0:ℝ) h,‖velocity u-Real.exp u • cache‖≤Real.sqrt lev+εh := by
    intro u hu
    have hv := regular_velocity_bound prior hDprior hmom hh z hz hu
    have he : velocity u-Real.exp u • cache=centered u-Real.exp u • (cache-trueCache) := by
      dsimp only [centered,exactCenteredVelocity,trueCache,velocity]
      rw [smul_sub]
      abel
    rw [he]
    have hb := (norm_sub_le _ _).trans (add_le_add hv (hcache u hu))
    exact hb.trans (by have hc : 2*sourceOracleAccuracy≤1 := by norm_num [sourceOracleAccuracy]
                       nlinarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (η*lev))])
  exact source_prefix_readout hh A.2.2.1 A.2.2.2.1 z cache raw flow velocity post
    (Real.sqrt_nonneg _) hεlev hL hshort n hn hprefix.1 hprefix.2 hnear hcenter

/-- Literal full-horizon lem:predictor_guarantee. -/
theorem source_predictor_guarantee (S : SourcePredictorCalibration)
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
    let _velocity := exactElapsedVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    RegularPoint prior (s:=s) hDprior hmom hh (p.ell d) c.D lev Creg z →
    sourceAccurateBefore mesh s sourceOracleAccuracy (Real.sqrt (η*lev)) z cache oracle
      (SqrtDiffusion.Channel.posteriorMean prior) ((c.Jp+1)*c.m) →
      let W := squareWeights h c.m c.Jp c.r A.2.2.1 A.2.2.2.1
      let N := (c.Jp+1)*c.m
      let point := sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N
      let speed := sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N
      ∀ t∈Icc (0:ℝ) h,
        ‖point t-flow t‖≤h*Real.sqrt (η*lev)/2 ∧
        ‖SqrtDiffusion.Channel.posteriorMean prior (s+t) (point t)-Real.exp t • cache‖≤3*Real.sqrt lev ∧
        ‖SqrtDiffusion.Channel.posteriorMean prior (s+t) (point t)-speed t‖≤Real.sqrt (η*lev) := by
  intro T p c Creg lev A mesh raw flow velocity hlo hhi hz hacc W N point speed t ht
  have hs := source_predictor_guarantee_strong S hphys hd hds hε hε1 hδ hδ1 hη hη1
    prior hDprior hmom hh z cache oracle hlo hhi hz N le_rfl hacc
  have hterminal : mesh.time N=h := elapsedTime_terminal h c.Jp A.2.2.1
  have ht' : t∈Icc (0:ℝ) (mesh.time N) := by simpa only [hterminal] using ht
  refine ⟨(hs.1 t ht').1,(hs.1 t ht').2,?_⟩
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    exact hs.2.2 rfl
  · apply hs.2.1 t
    exact ⟨ht.1,show t<mesh.time N from hlt.trans_eq hterminal.symm⟩

end SqrtDiffusion.CurrentUpper
