import SqrtDiffusion.Algorithm.DigestionRightMeasured

/-! Measured/counted version of the literal right-cell program, on the
original finite independent native tape with no additional primitive. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Digestion
namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => OneCoin.Seed
variable {d r n N J q : ℕ} {L : Type} [MeasurableSpace L]

def ReadyVisit.driftRight (x : ReadyVisit d r L) (score : ℝ → V[d] → V[d])
    (η R : ℝ) (l : L) (u : ℝ) (y : V[d]) : ScoreProgram (Fin d) V[d] :=
  physicalLearnedResidualProgram (x.s l) η R
    (computedGuideForceRight x.mesh x.weights (x.z l) (x.cache l) (x.node score l) x.cells η) u y

def ReadyVisit.rightReadout (x : ReadyVisit d r L) (n : ℕ) (score : ℝ → V[d] → V[d])
    (η R h : ℝ) (hh : 0 ≤ h) (v : L × Seed d n) : V[d] :=
  (run score (visitAfterCacheRight x.mesh x.weights x.cells (x.s v.1) (x.precision v.1)
    (x.z v.1) (x.cache v.1) (x.noise v.1) η R h hh v.2)).1

theorem ReadyVisit.rightReadout_eq_execute (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V[d] → V[d]) (η R h : ℝ) (hh : 0 ≤ h) (v : L × Seed d n) :
    x.rightReadout n score η R h hh v =
      (execute d n (fun u y => (run score (x.driftRight score η R v.1 u y)).1)
        η η h (x.gamma score η h hh v.1) v.2).2.1 := by
  let m := x.mesh
  let w := x.weights
  let z := x.z v.1
  let cache := x.cache v.1
  let op := zeroStartupOracle m cache (paidGaussianNode m (x.s v.1) (x.precision v.1) cache (x.noise v.1))
  let O := x.node score v.1
  let tab := (run score (paidPredictorTree m z cache op x.cells)).1.2
  have hTable := (paidPredictorTree_represents_history m z cache op score x.cells).2
  have hM := (actualNodalTable_represents_guides m w z cache op score x.cells η).1
  have hF := right_table_force m w z cache O tab x.cells η hTable
  unfold ReadyVisit.rightReadout visitAfterCacheRight
  rw [run_bind]
  change (run score (ScoreProgram.map _ (executeOracle d n
    (physicalLearnedResidualProgram (x.s v.1) η R
      (computedGuideForceRight m w z cache (cachedTableOracle m cache tab) x.cells η))
    η η h (fun u => computedGuideMean m w z cache (cachedTableOracle m cache tab) x.cells η
      (projIcc 0 h hh u)) v.2))).1 = _
  rw [hF,hM,run_map,run_executeOracle]
  rfl

theorem ReadyVisit.rightReadout_measurable (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (η R h : ℝ) (hh : 0 ≤ h) :
    Measurable (x.rightReadout n score η R h hh) := by
  have hg := (x.guide_and_drift_measurable score hs η R h hh).1
  have hF := x.forceRight_measurable score hs η
  have hU : Measurable (fun p : (L × ℝ) × V[d] => x.s p.1.1+p.1.2) :=
    (x.ms.comp measurable_fst.fst).add measurable_fst.snd
  have hval : Measurable (fun p : (L × ℝ) × V[d] =>
      Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2) :=
    (Oracle.measurable_normalizedField hs).comp (hU.prodMk measurable_snd)
  have hscale : Measurable (fun p : (L × ℝ) × V[d] =>
      (1+η) • Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2) :=
    (show Measurable (fun _ : (L × ℝ) × V[d] => 1+η) from measurable_const).smul hval
  have hRes : Measurable (fun p : (L × ℝ) × V[d] =>
      (1+η) • Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2 -
        computedGuideForceRight x.mesh x.weights (x.z p.1.1) (x.cache p.1.1)
          (x.node score p.1.1) x.cells η p.1.2) := hscale.sub (hF.comp measurable_fst)
  have hD : Measurable (fun p : (L × ℝ) × V[d] => (run score (x.driftRight score η R p.1.1 p.1.2 p.2)).1) := by
    simpa only [ReadyVisit.driftRight,physicalLearnedResidualProgram_run,clipField,scoreResidual] using
      measurable_radialClip measurable_const hRes
  have hEq (v : L × Seed d n) : x.rightReadout n score η R h hh v =
      (run score (executeOracle d n (x.driftRight score η R v.1) η η h
        (x.gamma score η h hh v.1) v.2)).1.2.1 := by
    rw [x.rightReadout_eq_execute,run_executeOracle]
  rw [funext hEq]
  exact measurable_oneCoinEndpoint n (x.driftRight score η R) score η η h
    (x.gamma score η h hh) hD hg

def ProgramConfig.rightAddressedStep (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d]) :
    State N V[d] → AddressedRowSeed c d N J q → State N V[d] :=
  addressedSeedStep (c.draw score) (fun k => (c.readyAt hm hr k).rightReadout c.order score
    c.eta (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le)

theorem ProgramConfig.rightAddressedStep_measurable (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (c.rightAddressedStep (J := J) (q := q) hab hN hm hr score)) :=
  measurable_addressedSeedStep _ (c.draw_measurable hab hN score hs) _ (fun k =>
    (c.readyAt hm hr k).rightReadout_measurable c.order score hs c.eta
      (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le)

theorem ProgramConfig.rightAddressedStep_terminal (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (x : State N V[d]) (hx : x.1 = terminal N)
    (g : AddressedRowSeed c d N J q) : c.rightAddressedStep hab hN hm hr score x g = x :=
  addressedSeedStep_terminal _ _ x hx g

end SqrtDiffusion.Algorithm.Digestion
