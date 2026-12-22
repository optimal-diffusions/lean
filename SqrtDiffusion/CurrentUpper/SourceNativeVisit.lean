import SqrtDiffusion.CurrentUpper.SourceNativeTable
import SqrtDiffusion.CurrentUpper.CorrectorOutputCongruence

/-! Every actual native visit uses the source right-cell force and source
Gaussian mean. The endpoint identity holds even on invalid private seeds;
its trace bound retains the native zero-call invalid branch. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open Set SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
variable {d r n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceNativeVisit_value (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (z cache : X) (noise : ℕ → X)
    (seed : Seed d n) (score : ℝ → X → X)
    (hzero : m.time 0=0) (hclock : ∀ i,m.time i<m.time (i+1)) :
    let O:=sourceOracle m cache (sourceGaussianValue m s a cache noise (SqrtDiffusion.Oracle.normalizedField score))
    let force:=boundedGuideForce eta cache (sourceRightGlue m.time (causalVelocity m w z cache O) 0 cells)
    let gamma:=sourceCurveMean eta cache (sourceRightGlue m.time (causalPoint m w z cache O) z cells)
    (run score (visitAfterCacheRight m w cells s a z cache (sourcePhysicalNodeNoise m noise)
      eta R H hH seed)).1=
      (run score (correctorScoreProgram d n s eta R H gamma force seed)).1 := by
  intro O force gamma
  let res:=(run score (digestionPredictorTree m z cache
    (paidGaussianNode m s a cache (sourcePhysicalNodeNoise m noise)) cells)).1
  have Htable:=sourceNativeTable_represents_force_mean m w cells s a eta z cache noise score hzero hclock
  change computedGuideForceRight m w z cache (cachedTableOracle m cache res.2) cells eta=force ∧
    computedGuideMean m w z cache (cachedTableOracle m cache res.2) cells eta=gamma at Htable
  have he : EqOn (fun u => gamma (projIcc 0 H hH u)) gamma (Icc (0:ℝ) H):=by
    intro u hu
    change gamma (projIcc 0 H hH u)=gamma u
    rw [projIcc_of_mem hH hu]
  rw [←correctorScoreProgram_congr_interval d n s eta R H hH _ _ force he seed]
  rw [correctorScoreProgram_value]
  rw [visitAfterCacheRight,run_bind]
  change (run score ((executeOracle d n
    (physicalLearnedResidualProgram s eta R (computedGuideForceRight m w z cache (cachedTableOracle m cache res.2) cells eta))
    eta eta H (fun u => computedGuideMean m w z cache (cachedTableOracle m cache res.2) cells eta
      (projIcc 0 H hH u)) seed).map (fun out => out.2.1))).1=_
  rw [Htable.1,Htable.2,run_map,PhysicalTime.run_executeOracle]
  rfl

theorem sourceNativeVisit_trace_le (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (z cache : X) (noise : ℕ → X)
    (seed : Seed d n) (score : ℝ → X → X) :
    (run score (visitAfterCacheRight m w cells s a z cache (sourcePhysicalNodeNoise m noise)
      eta R H hH seed)).2.length≤cells-max 1 m.startup+n :=
  visitAfterCacheRight_replies_le m w cells s a z cache (sourcePhysicalNodeNoise m noise)
    eta R H hH seed (run_replies score _)

end SqrtDiffusion.CurrentUpper
