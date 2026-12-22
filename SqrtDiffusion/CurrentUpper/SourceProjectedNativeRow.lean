import SqrtDiffusion.CurrentUpper.SourceFiniteRecording
import SqrtDiffusion.CurrentUpper.SourceAugmentedRows
import SqrtDiffusion.CurrentUpper.SourceNativeProjection

/-! Pointwise finite-record form of the original raw addressed native row.
The selector bank and the chosen addressed corrector seed are unchanged. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceFiniteAddressReadout (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (k : Addr N J) :
    SourceFiniteLabels d (c.Jp*c.m) × SqrtDiffusion.Simulation.OneCoin.Seed d c.order → X:=
  (sourceFiniteReady (squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr)
    (squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b k.1) (c.eta*c.stepAt N k.2/c.Ca)
    (fun j => continuous_iff_continuousAt.mpr fun x => ((squareBasis j).hasDerivAt x).continuousAt)).rightReadout
      c.order score c.eta ((sourceProgramConfig c).localRadius (c.stepAt N k.2)) (c.stepAt N k.2)
      (c.stepAt_pos hab hN k.2).le

theorem measurable_sourceFiniteAddressReadout (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (k : Addr N J) :
    Measurable (sourceFiniteAddressReadout c hab hN hm hr score k):=
  (sourceFiniteReady _ _ _ _ _ _).rightReadout_measurable _ score hs _ _ _ _

def sourceProjectedDraw (c : ProgramConfig) (score : ℝ → X → X) :
    State N X × RawVisitSeed d q → Draw J (SourceGridData d (c.Jp*c.m)):=
  seededRound (c.nativeSelector score) (sourceProjectedRecorder c c.m score)

theorem measurable_sourceProjectedDraw (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceProjectedDraw (N:=N) (J:=J) (q:=q) c score):=
  measurable_seededRound _ _ (c.nativeSelector_measurable hab hN score hs)
    (measurable_sourceProjectedRecorder c c.m score hs)

theorem sourceNativeRow_projected (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (x : State N X)
    (g : AddressedRowSeed c d N J q) :
    (sourceProgramConfig c).rightAddressedStep hab hN hm hr score x g=
      addressedSeedStep (sourceProjectedDraw c score) (sourceFiniteAddressReadout c hab hN hm hr score) x g := by
  classical
  by_cases hx : x.1.val<N
  · simp only [ProgramConfig.rightAddressedStep,addressedSeedStep,ite_eq_left hx]
    change (nextSite x.1 (c.nativeSelector score (x,g.1.1)),_)=
      (nextSite x.1 (c.nativeSelector score (x,g.1.1)),_)
    congr 1
    let j : Level J:=c.nativeSelector score (x,g.1.1)
    let m:=squareMesh (c.stepAt N j) c.m c.Jp c.r hm hr
    have hsize : (c.Jp+1)*c.m≤m.startup+c.Jp*c.m:=by
      change (c.Jp+1)*c.m≤c.m+c.Jp*c.m
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact congrArg (fun program => (run score program).1)
      (sourceNativeProjection_visit m (squareWeights (c.stepAt N j) c.m c.Jp c.r hm hr)
        x.2 (SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b x.1) x.2)
        (uniformClock c.a c.b x.1) (c.eta*c.stepAt N j/c.Ca) c.eta
        ((sourceProgramConfig c).localRadius (c.stepAt N j)) (c.stepAt N j) (c.stepAt_pos hab hN j).le
        g.1.2 ((c.Jp+1)*c.m) hsize (g.2 (x.1,j)))
  · simp only [ProgramConfig.rightAddressedStep,addressedSeedStep,ite_eq_right hx]

end SqrtDiffusion.CurrentUpper
